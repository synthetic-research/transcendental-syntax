# Eng thesis §49: direct audit of the 2026 HAL v2 PDF

> **Dated note (18 October 2026):** cites modules since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.

**Primary-source status, 18 October 2026: VERIFIED IN UPLOADED TYPESET PDF.** The researcher provided the actual 443-page *An exegesis of transcendental syntax*, cover marked **HAL tel-04179276v2, submitted 18 March 2026**. The edition note (PDF p. 5, printed p. 4) states that only English prose was revised, with **no changes to definitions, proofs, technical content or scientific claims**. Sections §49.10–§49.38 were extracted and checked against rendered pages of this **primary v2 typeset PDF**; the older third-party 2023 transcription is no longer the evidence basis for the findings below. We have not read and audited the *entire* 443-page thesis.

Official records: [HAL v2](https://hal.science/tel-04179276v2), [HAL record](https://hal.science/tel-04179276).

**Page convention below:** “PDF p.” counts the first PDF page as 1, which is one above the thesis's printed page number around Chapter 7.

## New formal-model obstruction requiring direct thesis comparison (19 October 2026)

A [Lean-checked principal-unifier counterexample](principal-duality-counterexample.md) exists **within our current 2022-style source-inspired formalization**: a connected ray-injective diagram satisfying both model correctness predicates, and a selected edge with an explicitly principal underlying-equation unifier, can yield a canonical fused source star whose surviving linked rays are **not `Dual`**. A closer check of the actual thesis §§48.2–48.8, 49.7, 49.10, 49.16, 49.27, 49.30 and 49.34 now directly confirms **nested colours are permitted**, neutral and coloured heads are incompatible under the stated polarised-signature relation, dependency links require *all* coloured symbols in C, and the underlying equations erase polarities. The fixture now selects all three signed symbol families, proves `all_link_colours_selected`, and chooses opposite-end numeric indices 0–1 and 1–0 with `endpoint_positions_distinct` (even the literal version of §49.16's endpoint-index inequality). Both stronger witnesses pass Lean CI. **This is still not a demonstrated contradiction of §49.33 or §49.37**, because the thesis's exact α-unification versus our `Dual`, successful whole-constellation rewrite, and quotient equivalence have not been proved identical. It sharply elevates the question: is there an additional primary-source condition preventing the example, or must the unconditional residual dependency-graph preservation be restricted? The original 2020 grammar's narrower handling of nested colours must not be inferred from the model's separate `correct2020` predicate.

## Confirmed source definitions

| Thesis anchor | PDF pages | Primary text (verified in v2 PDF) | Formalization implication |
| --- | --- | --- | --- |
| §48.14 | 232 | `IdRays(Φ) = {(i,j) | i ∈ IΦ, j ∈ IΦ[i]}`; the constellation is indexed, possibly infinite | Separate source-template ray identities from ray *occurrences* at diagram vertices |
| §49.10, §§49.12–49.14 | 234–236 | Dependency graph has star-index vertices and unordered ray pairs as edges; `deg^Φ_C` counts neighbouring rays **in the constellation dependency graph** | Global dependency degree must not be silently identified with a diagram-local edge incidence count |
| §49.16 | 236–237 | Connected nonempty finite multigraph with maps to dependency graph **and**, for each diagram vertex `v`, an injection `δ_v : Neigh(v) → IdRays(δ(v))` assigning each incident edge a chosen ray; a further selected-endpoint distinctness clause | Ray-link *simplicity alone* is insufficient; the 2022 shared-ray fan is inadmissible under the **thesis definition**. The existing `DiagramRayInjective` is a candidate restriction, not a theorem of full thesis equivalence |
| §49.18 and Figure 49.4 | 237–238 | Two distinct occurrences of **the same source star** are explicitly permitted; an undirected template dependency link does not identify which occurrence supplied each ray | Link-endpoint occurrence identities require explicit data; loops and orientations require special care |
| §49.21 | 238 | Prints `free(δ) := multiset{r ∈ IdRays(Φ) | deg^Φ_C(r)=0}`, referencing the **dependency graph degree**, not the selected diagram edge incidence | This is an **additional source-fidelity tension**: it appears to count globally disconnected template rays even though the prose calls these free rays *of a diagram*. Our `FreeRays.lean` uses occurrence-local unused ports. Resolve the relation with duplicated occurrences/unused connectable rays before claiming equivalence |
| §49.27 | 239 | Edge equations get **per-diagram-vertex** variable renaming; `Prob(δ)={eq(e) | e ∈ Eδ}` written as an extensional set | `ScopedTerm` correctly separates variable scopes in intent; Lean edge-indexed family retains multiplicities intentionally |
| §49.30, §49.32 | 240–242 | Two-star fusion deletes selected rays, applies unifier, and the associativity lemma assumes all relevant fusions succeed; proof explicitly says rays are uniquely connected | Conditional algebraic composition does not substitute for graph construction |
| §49.33 | 242 | Defines separate **distinct-vertex contraction** (merged occurrence/reconnected remaining edges) and **same-vertex contraction** (delete one edge and both of its rays at the existing vertex) | Need distinct formal constructors for contracted graph and local loop rewrite, both with exact old/new ray-position correspondences |
| §49.34–§49.37 | 243–244 | Actualisation defined for **correct** diagrams (solvable `Prob(δ)`); termination, confluence and one-step actualisation invariance stated | Formal proof targets, not yet supplied by PR #23 |
| §49.38 | 244 | For **correct** diagrams states exactly **`|Eδ|`** contraction steps to actualisation | The 2022 `|P(δ)|` equation-set cardinality concern **does not apply to the thesis statement**; edge identities still matter |

## Substantive open issues now independently visible in the typeset PDF

### (1) Source-template deletion versus repeated diagram occurrences, §49.33

For distinct vertices `v,v′` mapped to template star indices `i,i′`, the printed contraction sets
`IΦ′ := IΦ − {i,i′}`, specifies a fresh `i_w ∉ IΦ` and `Φ′[i_w]` as the fused star, puts `δ′(w)=i_w`, and keeps `δ′(x)=δ(x)` at other vertices.

**Two immediate literal typing questions:**
- The displayed definition omits adjoining `{i_w}` to `IΦ′`, yet tries to evaluate `Φ′` at `i_w` and use it as a vertex label. This likely requires an implicit fresh-index insertion but should be formalized explicitly rather than assumed.
- Repeated occurrences are allowed by §49.18/Figure 49.4. If an unaffected occurrence `u` shares `δ(u)=i`, the global deletion of `i` leaves `δ′(u)=i` without that star in `Φ′`. It is not enough to simply add the fresh index. We need occurrence-local repacking or another **sourced** account of constellation updates.

Neither issue proves the underlying intended operation is impossible. They show that the printed formula is not directly a well-typed implementation specification under the literal global constellation reading.

### (2) Free rays of a diagram versus globally unconnectable rays, §49.21

The displayed formula is **exactly** in terms of `deg^Φ_C` defined in §49.13 on the *entire dependency graph*. As written it does not mention `Gδ`, its edge set or the per-vertex `δ_v` injections in the membership condition, and ranges over `IdRays(Φ)`, **not** a sum of port occurrences in `Vδ`. Therefore, its relationship to free ray occurrences in a selected (possibly repeated-star) diagram is not established by the displayed formula.

**Potential intended meanings to test, not to assume:** “globally free” means incapable of any dependency link (as in §49.14), versus “diagram free” means an occurrence not used by a *selected link* (as in existing Lean `FreeRays.lean`). These predicates differ whenever a connectable ray goes unused in a selected diagram, and duplication creates another multiplicity discrepancy. This is a **separate theorem-domain/source-interpretation gate** from §49.33.

### (3) Literal edge-incidence assignment and loop endpoint identity, §§49.16, 49.33

The typeset §49.16 (PDF p. 237) defines `δ_v : Neigh(v) → IdRays(δ(v))` on the **set of incident edges** (not on individual edge ends). It also prints `δ_v(e) ≠ δ_{v′}(e)` for all `v,v′` with `end(e)={v,v′}`, without excluding `v=v′`. Meanwhile §49.33 (PDF p. 242) explicitly admits `v=v′` and deletes **two distinct** selected rays of the star for a selected graph self-loop.

This is a **source-level loop-incidence tension**. For `v=v′`, the printed distinctness condition would demand `δ_v(e) ≠ δ_v(e)`, and a single-valued `δ_v(e)` cannot represent two selected local ray positions in that case. It could be understood as shorthand for a two-ended incidence assignment, but the printed definition does **not** itself specify that repair. The §49.16 condition should therefore not be imported literally into Lean alongside the §49.33 loop branch without deciding and documenting an interpretation.

In `DiagramIncidence.lean`, our **separately marked candidate construction** treats each indexed edge end `(e,side)` as a distinct incidence. The theorem `DiagramOver.rayInjective_iff_incidencePortInjective` proves, for the **existing presented-diagram carrier which already satisfies ray-link simplicity**, that occurrence-wise ray injectivity is equivalent to injectivity of edge ends into original ray ports. This accommodates graph loops with two distinct ray positions. It is *not a theorem* that the thesis's literal `δ_v` definition already denotes this structure; it is a possible precise repair subject to source-fidelity decision.

### (4) Exact ray reindexing and loops, §49.33

The printed distinct-vertex update redirects edge endpoints to `(i_w,j′)` while the fused star consists of a new indexed family of residual rays from both sides. A rigorous implementation needs a **tagged old-port to new-ray-index map** for all survivors, including original positions that collide numerically across the two old stars. `FusionStar.fusedStarOriginalPort` is a first step but there is no new source `Star` yet.

Self-loops are explicitly addressed by the *second branch* of §49.33; neither the paper nor our current `FusionStar` justifies applying the non-loop two-star disjoint sum to a self-loop. The proof must allow other graph edges to become **vertex loops** with distinct surviving ray ports.

### (5) Relation to the 2022 paper

The thesis solves two **version-specific** obstacles we previously identified: it explicitly enforces locally injective edge-to-ray use (§49.16), and it states the exact-step theorem for **correct** diagrams in **`|Eδ|` steps** (§49.38). It does **not** prove that the less restrictive 2022 diagram grammar is equivalent, or repair 2022's shared-ray case automatically.

## Lean progress after direct source audit (18 October 2026)

The graph-topology and two *local star* branches of the thesis's §49.33 have now been separated into source-only Lean modules; the [ownership blueprint](module-ownership-blueprint.md), §2, maps them to the current modules.

- `ContractionCarrier.lean` defines explicit surviving edge identities and a vertex contraction carrier and proves that **all original walks map to contracted walks** and that the carrier remains **connected**. A surviving chord between the merged vertices becomes a graph self-loop; edge identities are not collapsed.
- `ContractionIncidence.lean` proves that on a ray-injective source diagram, every remaining edge-end retains a nonconsumed original occurrence port, is attached to the correct new graph vertex, and cannot collide with another edge-end's original port. It additionally proves the **old occurrence-local free-port predicate** is invariant on all *surviving* ports when the chosen edge is removed.
- `FusionLoop.lean` is **not** two-star fusion: on an original graph self-loop it proves the two source rays have one common indexed source star, selected indices are distinct, surviving ray positions are exactly those remaining after deletion of both, and coloured ray substitutions compose there. `FusionStar.lean` remains the non-loop counterpart.

These are mathematical fragments, not a reconstructed `PresentedDiagram` or a proof of §§49.37–49.38. They do **not** resolve the printed loop-edge incidence ambiguity, the global `free(δ)` degree formula, or deletion of a source template index still referenced by another occurrence.

## Later formal contraction checkpoint (18 October 2026)

The source-only implementation has now distinguished:

- A fully checked **contracted graph carrier** with exact surviving edge identities, graph-walk/connectedness preservation and a separate selected-self-loop vertex bijection.
- A **certified Fin-reindexed `FiniteMultigraph` conditional on explicit bijections** of the contracted vertex/edge inventories. General existence of those certificates is not yet proved.
- A bijection of all surviving old occurrence ports to contracted ray ports, and an exact bijection of **occurrence-free** rays together with equality of their complete coloured source terms under old-scope substitution. `ContractionStarTerms.lean` checks that every retained edge end reads a valid source ray and that the lookup value is witness-independent. This does not resolve the displayed **global degree** formula for `free(δ)` in §49.21.
- A conditional theorem that literal global deletion of selected source-template labels strands any unaffected vertex that uses the same template. This is a **typed statement**, not an unconditional fixture.
- Two explicitly **candidate**, mathematically distinct source-template policies: (i) keep all old templates and adjoin an unused label, assuming such a label exists; (ii) a **total countable reindexing** `i ↦ i+1` that preserves every old template at a positive index and reserves `0` for the fused star. The second works even for a constellation with full `Nat` support, transports the original dependency-edge and diagram-presentation witnesses with ray positions and duality unchanged, and proves that every *contracted vertex* has a defined label.

Neither candidate source-index policy is derived from §49.33's printed formula; changing an ambient constellation's support may change its dependency graph and the status of saturation. The current `SourceDiagram` quotient identifies independent variable α-renaming and labelled graph isomorphism, **not arbitrary source-template index permutations**. Thus source-index-shift *equivalence* is a separate mathematical question.

The missing step remains the construction of the **actual fused `RawStar`** (including repacking old occurrence-scoped variables into Nat), reconstruction/duality of **every updated link** over the new raw constellation, and then source-diagram and actualisation invariance. The [ownership blueprint](module-ownership-blueprint.md), §2, records what has since been proved. No proof of thesis §§49.37–49.38 is claimed.

## Immediate research disposition

1. **Source-fidelity first:** specify the thesis's indexed template ray and occurrence-level per-vertex injection separately; inspect the global-vs-local free-ray distinction against actualisation and source examples.
2. Resolve the §49.16 **edge-versus-incidence loop ambiguity**, and design and test the `IΦ′` / repeated-occurrence index-domain counterexample before claiming well-typed graph contraction.
3. Construct two different contraction branches: distinct endpoints and self-loop; use tagged surviving positions, preserve every remaining edge, and check connectivity, duality, ray injections and the source diagram domain.
4. Prove invariance of actualisation at the correct equivalence/quotient level; require an exact `|Eδ|` reduction theorem only after it.
5. Keep the 2020, 2022, and thesis variants **explicitly separate**.

**PR #23 was merged on 19 October 2026.** The v2 primary PDF is now available and the source comparison is upgraded from transcription-based to verified primary text for the pages listed, not for the entire thesis.
