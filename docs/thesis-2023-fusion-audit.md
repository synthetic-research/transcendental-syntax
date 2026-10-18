# Eng 2023 thesis: §49 source audit from indexed 2023 transcription

Date: 18 October 2026. **Evidence grade: indexed third-party reproduction of the original 2023 manuscript, *not* direct examination of the HAL PDF.** The official [HAL record](https://hal.science/tel-04179276) and [file URL](https://hal.science/tel-04179276/file/main.pdf) both return an Anubis access denial to the current research tools. A full text excerpt of the 2023 manuscript is indexed from [this Scribd reproduction](https://www.scribd.com/document/766793480/Main); the quoted section/figure numbers below come from that reproduction. Direct HAL PDF page verification is **pending**. A newer HAL v2 was deposited March 18, 2026; its author's note says English prose was corrected, with mathematical content unchanged. Avoid presenting the scraped 2023 transcription as primary PDF verification.

## Source-level differences already relevant to draft PR #23

| Manuscript anchor | What the indexed 2023 manuscript states | Consequence |
| --- | --- | --- |
| §49.10 | Dependency multigraph has edges indexed by unordered ray-position pairs in **source-star indices** | Keep source dependency edges separate from **diagram-occurrence** ray memberships |
| §49.16, pp. 234–235 | A diagram adds **for each diagram vertex** `v` an injection `δᵥ : Neigh(v) → IdRays(δ(v))`, assigning each incident edge a ray at that occurrence, plus endpoint selected-ray distinctness | The 2022 graph-simple two-edge fan is **not** thesis-admissible. Our restricted `DiagramRayInjective` captures one substantial condition but is **not an adequacy proof** of the full thesis diagram definition |
| §49.18, pp. 235–236 | Explains why loops and repeated occurrences of **the same source star** make an undirected dependency edge ambiguous; the diagram's per-vertex injections identify the chosen endpoint rays | Our `DependencyEdge` ordered source/target occurrence rays addresses the issue structurally, but we must test loop orientation and repeats against the thesis rule |
| §49.27 | Equation `eq(e)` uses independent variable renamings **by diagram vertex**; `Prob(δ) = {eq(e) | e ∈ Eδ}` is printed as a set | Our `ScopedTerm` represents the occurrence-scoping, but our indexed family retains edge multiplicity intentionally |
| §49.30 | Fusion of **two stars** removes one selected ray from each and applies a solution substitution to the remaining rays, with separate α-renaming convention | `FusionStar.lean` implements a conditional occurrence-scoped analogue, not a source-star or diagram contraction |
| §49.32 | Associativity of fusion **if all fusions succeed**; proof explicitly assumes **unique ray connections** | Algebraic composition in `Fusion.lean` is relevant but cannot supply an unconstructed graph map |
| §49.33, pp. 240–241 | Distinct-vertex contraction merges their occurrences and reconnects remaining bonds; **same-vertex contraction is a separate case**, deleting only the edge and two rays from that existing star, substituting the solved equation | This is a **source-specified loop branch**, not an invented workaround. Formalise it distinctly. Preserve an edge that *becomes* a graph-vertex loop after a non-loop contraction if its ray endpoints remain separate |
| §49.34 | Defines actualisation for **correct** diagrams, where underlying problem solvable | Matches our thesis-targeted domain `correct2022` for this one aspect |
| §49.35–§49.37 | Termination, confluence and one-step actualisation preservation are stated; argument uses unification confluence and fusion associativity | These are proof targets, not yet Lean results for graph contraction |
| §49.38 | For **all correct diagrams**, asserts exactly **`|Eδ|` contraction steps**, not `|Prob(δ)|` | This addresses the separate 2022 **equation-set cardinality** concern by explicitly using graph-edge cardinality |

### A further textual ambiguity in §49.33: global source template versus local occurrence

For a contraction between distinct diagram vertices `v` and `v′` labelled by constellation indices `i` and `i′`, the indexed transcription says the new constellation's index set is `IΦ′ = IΦ − {i,i′}`, adds one fused star at a fresh index `i_w`, sets `δ′(w)=i_w`, and leaves other occurrence labels `δ′(x)=δ(x)`. This interacts nontrivially with the source's **explicitly permitted repeated occurrences**: some third diagram vertex `u ≠ v,v′` may have `δ(u)=i`, so merely removing template index `i` from the ambient constellation would make its unchanged label undefined.

This is a **textual tension to investigate** with the original typeset PDF and a concrete occurrence-repetition example. It is *not yet a formal counterexample* nor proof the thesis is incorrect. Possible resolutions may involve treating the updated constellation as a local working inventory or freshening all occurrence labels, but the transcription does not itself authorize any one interpretation. Do not silently implement one.

### Precise target for next research iteration

1. Seek direct primary PDF verification of §49.16–§49.38 (both HAL v1 and v2 as practical), especially formulas in §49.33 for repeated template occurrences and the same-vertex case.
2. Keep **2020, 2022 and thesis-2023** diagram admissibility separate. For thesis fidelity formalize per-vertex injections and endpoint distinctness, not only simple ray-link graphs.
3. Give independent **same-vertex** fusion and **distinct-vertex** contraction constructions; do not duplicate a star occurrence for a selected self-loop.
4. Prove graph contraction preserves the injective per-vertex ray assignment, connectedness, and well-typed edge labels, including resulting graph loops.
5. Preserve edge identities, using the thesis's exact `|Eδ|` step count. Duplicate-equation fixture remains useful as a historical comparison with 2022, but it no longer blocks the **2023** theorem's literal step-count statement.
6. Verify the diagram/constellation label-repacking rule before claiming full thesis equivalence.

**Disposition:** PR #23 remains draft. The indexed manuscript resolves the *shared-ray* and *step-count* version-selection issues for the thesis statement, but new graph/representation proof obligations remain.
