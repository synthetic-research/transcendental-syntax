# Study continuation — Fusion preserves occurrence-free rays and their actualised values

> **Dated note (19 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** The correspondence through the contracted carrier (`contractedFreePortBijection`, `contractedSourceRay`, `originalFreePort`, `contractedFreePort_afterEquationFusion`, `originalFreePort_afterEquationFusion`, `contractedFreePort_no_loss_no_duplication`) and the free rays of the occurrence-expanded constellation (`expandedFreeRay_principal_actualisation`, `expandedFreeRay_afterEquationFusion`, `expandedContractedFreeRay_afterEquationFusion`, `nonloopCanonicalExpandedFreeRay_afterFusion`, `loopCanonicalExpandedFreeRay_afterFusion`) no longer exist. Both concerned intermediate carriers and have no successor. On the step's diagram over Φ+φ, the free-port correspondence is `DiagramOver.contractEdgeFreePortBijection` (`ContractionFreePorts`), the free rays' values `DiagramOver.contractEdge_forward_freeRayTerm` (`ContractionFreePortValues`) and actualisation `DiagramOver.contractEdge_actualisation_instances` (`ContractionActualisation`). Also removed: `loopCanonicalFreeRay_value`, which is `DiagramOver.loopCanonicalFreeRay_subst` (`ContractionCarrierFreeRays`) at the solution's substitution; `nonloopCanonicalFreeRay_afterEquationFusion` and `loopCanonicalFreeRay_afterEquationFusion`, which follow from `DiagramOver.nonloopCanonicalFreeRay_subst` and `DiagramOver.loopCanonicalFreeRay_subst` with `DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation` (`Actualisation`); and `dual_family_of_joint_coloured_solution`, which is `dual_of_jointColouredInstance` (`ColouredResidualCompatibility`) at each edge.

19 October 2026. Scope: source-inspired formal calculus, following the checked `principalActualiseAt_transport` theorem.

## Motivation and source boundary

Eng–Seiller (2022), *Multiplicative Linear Logic from a Resolution-Based Tile System*, [arXiv:2207.08465](https://arxiv.org/pdf/2207.08465), Definitions 2.21–2.23, describe vertex-renamed underlying equations, principal unification, fusion and actualisation. Eng's thesis §49.33 also addresses graph-edge contraction, including a distinct self-loop case.

Our prior studies showed that the source's printed template-indexed `IdRays(delta)` cannot generally recover the separate output values of repeated occurrence rays, and proved that **occurrence-indexed principal actualisation transports under diagram isomorphism and source-star alpha-renaming**. The next obligation was to check whether fusion could also preserve exactly the *same* free occurrence inventory and evaluated terms.

We DO NOT replace the printed source definitions by fiat. The declarations below concern the explicitly defined Lean reconstruction. Crucially, this study does **not** assume the contracted carrier is necessarily a genuine new source diagram.

## 1. Indexed free-ray preservation on the contracted graph carrier

The previously checked `ContractionStarTerms.lean` constructs an index bijection:

```
delta.contractedFreePortBijection(e0) :
  IndexBijection (FreeOccurrence(delta)) (ContractedFreeOccurrence(delta,e0))
```

It is valid whether `e0` connects distinct vertices or is a self-loop. It does not identify two positions because their ray terms, variable names, or source template labels agree. It transports the ORIGINAL ray occurrence and position.

The new `FusionFreeRayNaturality.lean` makes the bijective correspondence operational, giving both the source-indexed and contracted-indexed versions of the following commuting square:

```
old free occurrence p
       |                               |
       | contractedFreePortBijection         | actualise
       v                               v
contracted free occurrence p'       principal actualised value
       |                               ^
       | contractedSourceRay           | substitute residual MGU
       v                               |
fully coloured original ray -> selected-edge MGU
```

Given selected edge `e0`, its principal unifier `u`, and a principal solution `r` for the remaining underlying equations, the checked equality is

```
afterEquationFusion(delta,e0,u,r).actualisation(
    originalFreePort(delta,e0,p'))
  =
subst(r.substitution,
    subst(u.substitution, contractedSourceRay(delta,e0,p')))
```

The theorem `contractedFreePort_afterEquationFusion` proves this for EVERY contracted free port `p'`; `originalFreePort_afterEquationFusion` proves it for EVERY old free port. The separate `contractedFreePort_no_loss_no_duplication` rederives exact injectivity and surjectivity, rather than only a count of rays.

**Lean verified:** [commit `cbf548b5`](https://github.com/synthetic-research/transcendental-syntax/commit/cbf548b54b565c1ecceec7899dcc63731fd0ff78), [workflow 39164353930](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39164353930).

## 2. From a scoped carrier to actual indexed source syntax

`ContractionOccurrenceStars.lean` had already constructed a bona fide `RawConstellation` with one independent substituted `RawStar` per original graph vertex, plus a reserved slot for the fused star. It preserves the identity of distinct occurrences of the same source template; they may receive different substitutions.

`FusionSourceRayBridge.lean` now proves:

```
expandedPortRay(delta, principalSubst, fusedStar, p).value
  =
toSource(principal.actualisation(p), ScopeCode.forFin(...))
```

for EVERY old free occurrence `p`. The LHS is an actual `IndexedRay` in an actual raw constellation at source index `p.vertex + 1`. The RHS is the fully coloured principal residual, encoded from the old occurrence-scoped variable system into honest source Nat variables. `expandedFreeRay_principal_actualisation` proves it for arbitrary principal solution and fused star. `expandedFreeRay_afterEquationFusion` substitutes an explicit selected-edge MGU followed by a principal remainder solution. `expandedContractedFreeRay_afterEquationFusion` uses the inverse of the exact contracted-free-port map.

Canonical instances `nonloopCanonicalExpandedFreeRay_afterFusion` and `loopCanonicalExpandedFreeRay_afterFusion` instantiate the reserved fused star with the repository's actual canonical non-loop and loop fusion constructions, **using the SAME fully composed principal solution for the independently substituted occurrence stars**.

**Lean verified:** [`fe4c3e3a` workflow 39164381978](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39164381978), and [`6774fae3` workflow 39164463293](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39164463293).

**Precisely what the statement does NOT assert:** `expandedPortRay` at `p.vertex + 1` is in an old occurrence-specific reserved source star. The actual CONTRACTED graph vertex may be labelled by the new FUSED star at index zero. So this is a genuine membership and term-value theorem, but not yet a proof that the new contracted-vertex ray has the same value at its NEW fused-star position.

## 3. Exact canonical position map (non-loop and loop)

The new `FusionFreePositionBridge.lean` tests the complementary *index* statement:

- If a free occurrence `p` belongs to one of the selected endpoints of a non-loop edge, `FusionLocalSurvivor e0 p` follows from source-star availability and freedom from the selected edge; the previously verified `fusionLocalSurvivor_iff_unique_position` gives a UNIQUE `FusedStarPositions e0` position mapping back to `p`.
- If the selected edge is a self-loop and `p` is a free ray of its one endpoint, `LoopLocalSurvivor e0 p` follows, and the previously verified `loopLocalSurvivor_has_position` plus injection gives a UNIQUE one-star survivor position. The two linked ray positions are deleted from the same original star and no false duplicate is introduced.

**Lean CI verified:** the exact non-loop and self-loop endpoint-free-position theorem passed at code commit [`abe877b8`](https://github.com/synthetic-research/transcendental-syntax/commit/abe877b89c8c7e533ae88233e147af3142536a54), [workflow 39164739939](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39164739939). The actual new source finite index is unique under the corresponding `FusedStarPositions` or `LoopFusedPositions` inventory; no term-equality-based deduplication is used.

**What is now closed:** for every free occurrence on the fused endpoint, the canonical fused star has exactly one target position. **Still open:** combine that target position with the correctly reified **value at that same position in the canonical fused RawStar at source index zero**. The separate `expandedPortRay` theorem concerns an independently preserved occurrence-specific star at source index `v+1`, not yet the fused vertex.

## 4. A real obstruction to unconditional residual-source-graph reconstruction

This is not merely missing Lean plumbing. Source dependency edges carry a `Dual` proof for **coloured** rays, whereas the underlying equation problem unifies **colour-erased** terms. In general, `Dual` is existential unifiability of two initially selected rays, and is NOT stable under all substitutions.

The repository already has a stronger checked example, `PrincipalDualityCounterexample.lean`:

- an admissible connected ray-injective diagram has two distinct parallel edges and a free ray;
- the diagram satisfies the source-inspired 2020 and 2022 correctness conditions;
- both originally linked pairs are independently source-`Dual`;
- the selected edge's underlying equation has a PRINCIPAL unifier which also solves the entire two-link underlying equation family;
- nevertheless the two retained rays in the resulting **canonical fused RawStar** are provably **not `Dual`**: theorem `fusedCanonicalResidual_not_dual`.

Thus one **cannot** prove an unconditional theorem that arbitrary correct ray-injective source diagrams admit a reconstructed `ResidualEdgeRealisation` with all surviving `Dual` witnesses simply by applying the ordinary colour-erasing principal unifier. Additional hypotheses or genuinely different source polarity/unification semantics are required.

`ContractionResidualEdges.lean` correctly models this via an EXPLICIT `ResidualEdgeRealisation` input carrying selected indexed ray witnesses and `duality` at each surviving edge; it does not manufacture such witnesses by copying the old ones.

**Interpretive caution:** this establishes a failure in the declared source-inspired `Dual` plus colour-erased unifier setting. It is not a refutation of Eng's intended `§49.37` fusion theorem until the precise thesis semantic correspondence has been settled, especially all-colours selection and polarity handling.

## 5. Verified conclusions and next study

**Proved:** exact occurrence-free ray inventory survives edge deletion/contraction on the carrier; principal *big-step versus selected-edge-small-step* actualisation commutes at every retained free occurrence; fully coloured values exist in actual occurrence-expanded raw source stars, including canonical fused-star examples.

**Still open:** prove the fully coloured value equality at the newly identified canonical fused-star position (the index map itself is now checked), including variable-scope reification; supply all remaining colour-duality witnesses to form a genuine `PresentedDiagram` (this is **not unconditional** under the present `Dual` semantics, as the existing principal counterexample proves); subsequently prove an output-star quotient independent of the chosen principal solution. Eng's exact `AEx²` multiplicities remain a separate source-definition question.

**Next research priority:** identify a source-faithful sufficient condition on the principal unifier or linked rays under which surviving `Dual` certificates are preserved, or exhibit a new principled link discipline using the thesis's exact subjective colours and unification rules. Without that, declaring full graphical fusion naturality would be premature.


## 6. New Lean-verified result: exact CANONICAL fused-star value

The prior study had separately verified (a) the unique new fused ray position and (b) the fully coloured actualisation value, but had not related them **at the new fused-star position**.

The new [`FusionFreeRayValues.lean`](../TranscendentalSyntax/ContractionCarrierFreeRays.lean) proves for an old free occurrence `p` at a selected endpoint:

```
exists unique q : FusedStarPositions(e0),
    fusedStarOriginalPort(e0,q) = p
    and
    (nonloopCanonicalRawStar(e0,principalSubst)).ray(
       nonloopFusionIndex.backward(q))
      = toSource(principal.actualisation(p), scopeCode)
```

For a selected self-loop, the analogous `loopCanonicalFreeRay_value` uses `LoopFusedPositions` on the **single** old star, deleting both selected positions instead of inventing two occurrences.

The proofs `nonloopFusedRay_freeTerm` and `loopFusedRay_freeTerm` first establish that the selected edge's **actual indexed source star** denotes the free old occurrence ray, then combine it with the exact canonical index and the existing `nonloopCanonicalRawStar_ray` / `loopCanonicalRawStar_ray` source-reification theorems.

The specialized `nonloopCanonicalFreeRay_afterEquationFusion` and `loopCanonicalFreeRay_afterEquationFusion` further identify the value at that exact NEW canonical RawStar position with `subst(remainderMGU, subst(selectedEdgeMGU, originalFreeRay))`, source-reified, under the **complete principal solution** constructed by equation fusion.

**Lean verified:** [`b25c2243`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39165047685) for exact principal value; [`450f0f34`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39165144839) for canonical big-step/small-step equation fusion.

This closes the old free-occurrence -> new fused source-index -> fully coloured actualised VALUE commuting square for both non-loop and loop fusion, as long as fusion is interpreted at the explicitly defined source RawStar/carrier level.

## 7. New sufficient condition to reconstruct an ACTUAL residual source diagram

The existing `PrincipalDualityCounterexample.fusedCanonicalResidual_not_dual` remains decisive: colour-ERASED principal unification can destroy source `Dual` on surviving edges, so unconditional reconstruction from 2022 correctness and an erased MGU is invalid in the present formal calculus.

A new [`ColouredResidualCompatibility.lean`](../TranscendentalSyntax/ColouredResidualCompatibility.lean) defines the stronger mathematical certificate

```
JointColouredInstance A r s :=
  HasSelectedColour A r
  and HasSelectedColour A s
  and exists eta, subst eta r = subst eta (opposite s)
```

and proves `dual_of_jointColouredInstance`, by lifting the SINGLE shared variable namespace into `Dual`'s independently refreshed even/odd namespaces. The stronger family theorem `dual_family_of_joint_coloured_solution` permits ONE shared `eta` for **every** surviving indexed edge, rather than manufacturing unrelated witness substitutions.

Building on this, [`ColouredResidualRealisation.lean`](../Experiments/ColouredResidualRealisation.lean) constructs a proof-relevant `ColouredResidualCertificate` for a candidate new `RawConstellation`. Its fields include actual `IndexedRay` memberships, selected-colour tests, a shared coloured solution and its equations, and exact reflection of new edge-end port collisions into old endpoint identity. Crucially it does **NOT** include an assumed source `Dual` proof.

The theorem/definition `ColouredResidualCertificate.toResidualEdgeRealisation` **derives** all the missing `Dual` witnesses; then `toPresentedDiagram` constructs an actual **connected simple-ray-link source graph homomorphism**, and `toDiagramOver` its α-quotient registration, subject to old ray injectivity.

**Lean verified:** [`9957d4a8`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39165202797) for common-colour dual sufficiency; [`e6918056`](https://github.com/synthetic-research/transcendental-syntax/actions/runs/39165276211) for conditional actual residual source-diagram construction.

**Critical boundary:**

- This is a **sufficient**, not necessary, condition on residual linked rays. It requires an explicitly supplied common COLOURED solution; the source's original correctness condition concerns the COLOUR-ERASED underlying equations, and does not imply this stronger certificate.
- The constructed output is a genuine connected source `PresentedDiagram` with all local edge `Dual` witnesses. The theorem does NOT assert that it has been established `correct2022` or that its actualisation quotient and multi-step fusion normal form agree with Eng's thesis. Any additional correctness or saturation theorem remains a separate obligation.
- A certificate cannot be manufactured from an arbitrary principal erased substitution. In the existing counterexample it is mathematically unavailable.
- We do not claim that Eng intended to require a common coloured residual unifier. That is an **explicitly proposed reconstruction** whose adequacy must be judged against the 2022 definitions and the thesis's §49.27/§49.33 subjective-colour semantics.

## 8. Updated research disposition

**Closed in the declared reconstruction:**
1. Occurrence-free port bijection under contraction, including loops and repetitions.
2. Equality of whole-principal and selected-edge/remainder principal actualisation at every such free port.
3. Exact unique new fused-star position for every free occurrence at the selected endpoints.
4. Equality of the NEW canonical fused RawStar's fully coloured value with the old ray's actualised value, including exact non-loop/loop big-step/small-step fusion.
5. A genuinely constructed residual connected source diagram **conditional on** a coherent common coloured solution plus source index and port-reflection witnesses.

**Still open:**
1. Derive these coloured certificates from a **source-authorized hypothesis** of stellar fusion, or refine the source-inspired `Dual` and subjective-colour interpretation to match the original unification rule.
2. Show how every surviving original edge is mapped to the proposed new actual source-star index/position and that the resulting certificate is realized for concrete source fusion; the existence of an arbitrary certificate is not a proof it always exists.
3. Prove canonical output residual **star quotient independence from arbitrary principal-unifier choices**, and full quotient-level multi-step fusion invariant.
4. Return to the separate source-definition inconsistencies (thesis §49.21 ambient free rays, §49.52 recurrence gap and subjective colours) before claiming the exact `AEx^2` multiplicities.

Next investigation: study the original source's polarity-sensitive unification and actualisation conventions closely enough to decide whether the common-coloured-solution condition is natural, too strong, or replaced by an implicit change of `Dual` after fusion. Keep measured theorems separate from editorial emendations.
