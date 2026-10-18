# Primary-paper audit: diagram formation, fusion, and actualisation (18 October 2026)

> **Update, 18 October 2026 (after the audit below):** The [official HAL thesis record](https://hal.science/tel-04179276) is identifiable but blocks direct PDF downloads. A searchable **2023 thesis transcription** provides §49.16 (per-vertex injective edge-to-ray assignments), §49.33 (separate non-loop/loop contraction), and §49.38 (**correct diagrams**, **|Eδ|** reduction steps). These address the 2022 shared-ray admissibility and equation-set step-count concerns **in the thesis variant**, but the exact contraction of repeated source-star templates needs clarification. See [thesis 2023 audit](thesis-2023-fusion-audit.md). The full HAL typeset PDF is still **not independently inspected**; statements below about lacking thesis access refer to *primary PDF verification*, not absence of all thesis text.

**Provenance update (18 October 2026):** The researcher has now uploaded the **actual typeset 2026 HAL v2 thesis** (443 PDF pages, `tel-04179276v2`). Its §§49.10–49.38, including rendered mathematical pages, have been read directly. Refer to [the updated thesis v2 audit](thesis-2023-fusion-audit.md) for primary verification. The older statements below about inaccessible thesis PDFs, pending primary verification, and reliance on a secondary transcription describe the **earlier access state only** and are superseded.

**Additional primary-source fidelity issue:** §49.21 prints `free(δ)` in terms of `deg^Φ_C` from the **whole dependency graph** (§49.13) and ranges over template indices in `IdRays(Φ)`. Its relationship to unused **diagram-occurrence** ports is not stated. This is separate from the `IΦ′` and repeated-template index-domain tension in §49.33.

**Original scope (2020/2022 recheck):** independently re-read the primary Eng–Seiller 2020 and 2022 PDFs and Eng's primary 2023 defense slides. The old thesis-access caveat is now historical.

**Primary texts inspected**
- Eng–Seiller, *Stellar Resolution: Multiplicatives* (2020), [arXiv:2007.16077v1](https://arxiv.org/pdf/2007.16077).
- Eng–Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465).
- Eng, *An Exegesis of Transcendental Syntax*, **2026 HAL v2 typeset PDF**, §§49.10–49.38 (uploaded primary text, [HAL v2 record](https://hal.science/tel-04179276v2)).
- Eng, 2023 PhD defense slides, [PDF](https://engboris.refl.fr/documents/slides_phd.pdf).


## Source statements, strictly separated

| Question | 2020 primary paper | 2022 primary paper | Source-fidelity consequence |
| --- | --- | --- | --- |
| Star | Def. 10: **nonempty** finite indexed/multiset family of rays | Def. 2.3: finite indexed family (no nonempty qualifier in this definition) | Do not silently impose the 2020 nonemptiness premise in a 2022 formalization |
| Diagram formation | Def. 18: finite connected graph homomorphism **ray injective at each diagram vertex** | Def. 2.16: **nonempty** finite connected multigraph homomorphism, with a **simple ray-link graph** | Simplicity excludes repeated unordered ray pairs and ray-vertex loops, **not degree-two fans at a ray** |
| Port identity | Def. 18 explicitly describes incident edges and local rays at diagram vertex | Def. 2.16 prints `IdRays(δ) := {(δ(x), j) ...}`, even when occurrences of one source star repeat in Figure 11 | Printed template-index and intended occurrence-index identities must not be assumed identical; the robust three-distinct-template fan addresses both |
| Correctness | Def. 25: `free(δ) ≠ ∅` **and** `P(δ)` solvable | Def. 2.23: `P(δ)` solvable | The criteria are genuinely different |
| Small-step fusion | 2020 p. 6 says refined correspondence with Martelli–Montanari is *outside its scope* | Def. 2.22 states construction of `δ′`: solve `eq(e)`, remove the two endpoint rays, build `φ = θφ′₁ ⊎ θφ′₂`, merge endpoint vertices, reconnect their neighbours | The 2022 source asserts stronger graph-level claims, but does not specify how a different edge reusing a consumed ray is represented |
| Big-step evaluation | Def. 25 actualises a **correct** diagram | Def. 2.23 actualises a **correct** diagram | Output is indexed by free rays, after whole-problem substitution |

### Focused reread: 2022 Definition 2.22 (PDF page 15)

Steps (1)–(5) explicitly produce a **new diagram** after resolving the selected link. They discard **both selected ray positions**, substitute into the surviving rays, and redirect neighbouring links onto the merged occurrence. No operation in the five steps creates a replacement ray for another edge that used either consumed position, nor deletes such an additional edge. Consequently the rules are not sufficient, *as written*, to construct the promised new graph homomorphism on a shared-ray fan.

This is not merely a missing Lean implementation. `SaturationExamples.distinctTemplateFan_robust_fusion_obstruction` already certifies a **solvable** two-edge fan, with three distinct constellation indices, a simple ray-link graph under **both** port-identity readings, and no literal port-preserving residual if the first edge consumes the center ray. A different source-authorized rewrite interpretation might address it, but none is stated in Definition 2.22.

### Focused reread: 2022 Lemma 2.24 and Theorem 2.25 (PDF pages 15–16)

Lemma 2.24 asserts correspondence between a diagram reduction and partial Martelli–Montanari execution; its proof treats remaining equations by solving the chosen equation first, then propagating its substitution. This gives a clear **equation-level** intuition. It does **not** provide a case analysis or a construction of `δ′` for a ray reused by two links. An equation solver preserving all constraints is not by itself a well-formed graph contraction.

Theorem 2.25 states a reduction to the actualised star in `n = |P(δ)|` steps and is worded for **all** diagrams, though Definition 2.23 introduced actualisation for **correct** diagrams. Its induction also says zero links when `|P(δ)| = 0`. As `P(δ)` was defined in Definition 2.21 using set-builder braces, two distinct edges can produce **the same uncoloured scoped equation**. Thus `|P(δ)|` may be smaller than the number of edges if read literally as set cardinality. The Lean `underlyingProblem` deliberately uses an **edge-indexed family** (preserves multiplicities), not an extensional set. This is a **second independent source-faithfulness gate**, distinct from the shared-ray obstruction.

**Concrete set/cardinality test to formalize next:** two diagram vertices with distinct ray positions 0 and 1 on each side; both rays on the first vertex are identical `+c(a)`, both on the second identical `-c(a)`, and two distinct edges pair positions 0↔0 and 1↔1. Add an uncoloured free ray if comparing with 2020 correctness. Ray-injectivity and ray-link simplicity both hold. Both underlying equations are identical after occurrence scoping, so the *set* `P(δ)` has one element although the graph has **two** edges. One literal fusion removes one link, leaving another link as a graph-vertex loop (between distinct residual ray ports). Whether the source intended indexed multiplicity or an implicit special rule must be resolved before formalizing an exact-step theorem. This candidate is a source-level mathematical argument here; **the concrete Lean witness is not yet constructed**.

Theorem 2.25's reference to actualisation of an arbitrary diagram may also need an explicit correctness premise or failure semantics. This is a separate domain-of-definition question, not a claimed refutation.

### 2023 defense slide limitation

The primary defense slides present fusion **associativity when fusion succeeds**, up to α-equivalence, and conditional partial pre-execution. That supports a conditional local algebraic reading, **not** a theorem resolving the 2022 shared-ray fan, source-diagram quotient transport, or selected graph self-loops. Thesis-level §49 definitions remain unchecked until a readable primary thesis source is obtained.

## What PR #23 proves (and does not)

- `Fusion.lean`: principal unifier composition for an **edge-indexed** family of uncoloured equations.
- `Actualisation.lean`: compatible composition on source **coloured free-ray terms**.
- `FusionStar.lean`: for a selected edge joining **different** occurrences, a bijection between local surviving ray positions and the proposed merged-star index set; each retained coloured ray satisfies substitution composition.
- `FusionPorts.lean`: for **literal port-preserving residuals**, safety for every edge is equivalent to ray injectivity.
- `SaturationExamples.lean`: robust source-motivated **shared-ray counterexample**.
- **Not established:** an actual graph homomorphism after contraction, cycle/loop treatment, duality of all surviving edges, preservation of source diagram status, quotient invariance of fusion, or the exact paper's Theorem 2.25.

## Research decision

1. **Do not advance unconditional graph fusion on the 2022 carrier.** Document it as a proposed **partial** operation pending a sourced rule for shared-ray fans.
2. **Prioritize the 2020 ray-injective fragment** for the next *conditional* contraction theorem, while keeping it explicitly separate from complete 2020 correctness and any claimed thesis equivalence.
3. **First formalize the duplicate-equation multiplicity fixture**, and state any future step-count theorem by the number of **edge identities** unless a primary-source interpretation of `|P(δ)|` justifies another choice.
4. Require a source-grounded treatment of selected self-loops and residual edges becoming graph loops. A graph loop using **different ray positions** is not automatically a ray-link-graph loop.
5. Resolve full 2023 thesis primary wording and α-repacking before any claim that PR #23 implements the published fusion/actualisation equivalence.

**Disposition:** keep PR #23 draft and unmerged. Source definitions and Lean theorems are meaningful, but full published-calculus fidelity is **not certified**.
