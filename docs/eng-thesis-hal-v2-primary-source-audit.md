# Eng's thesis: a primary-source audit of the execution contracts and their logical limits

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**20 October 2026 · Primary-source study 8 · [Research tracker #99](https://github.com/synthetic-research/transcendental-syntax/issues/99)**

**Primary text:** Boris Eng, [_An Exegesis of Transcendental Syntax: A Journey into the Logical Machinery_](https://hal.science/tel-04179276v2), PhD thesis **defended June 2023**, **HAL version tel-04179276v2, submitted 18 March 2026**, 443 PDF pages. The author's **“Note on this edition”** (PDF p. 5) expressly says that the 2026 revision corrects **English prose only**, without changing mathematical definitions, proofs, technical content or scientific claims. Call this the **2023 thesis, 2026 revised text**; do not characterize the deposit as independently new 2026 mathematics.

**Access/evidence:** Read directly from the **user-provided 443-page primary PDF indexed in the research library**, not a search-result snippet or third-party transcription. Source sections checked against actual extracted pages include §§48.7, 49.16–49.23, 49.27–49.42, 49.50–49.56, 50.6–50.8, 51.7–51.20, 52.1–52.6, 64.9–64.10, 65.1–65.5, 68.21, 69.4, 69.27, 70.19–70.26, 86.5 and 87.2–87.4. **PDF page image rendering was unavailable in this session**, so visually delicate equation symbols are marked as needing typeset image confirmation when relevant. This is a **targeted source-level and elementary mathematical audit**, **not** a page-by-page examination of all 443 pages, a verification of all printed proofs, or a Lean theorem claim. Sources of operational terminology remain the thesis, not independently invented repairs.

**Governance:** #99 owns this reading; [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) remains the **sole research-priority/exit-gate authority**; [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) maintains the **source-discrepancy ledger**; [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) tracks **actual Lean theorem-to-source correspondence**. See existing [direct §49 typeset-PDF audit](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/thesis-2023-fusion-audit.md), [ambient versus local free rays](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/free-ray-global-local-source-audit.md), and [2022 nondeleting/source inventory comparison](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/2022-fusion-source-inventory-embedding.md). The obstructions repeated below were **already known in #30**; this study independently rechecks them and relates them to the thesis's later claims.

Evidence labels: **S** = thesis statement or source-author limitation; **M** = independent finite mathematical check (not Lean); **R** = *our proposed restriction/repair* rather than the printed thesis; **O** = source or proof obligation still open.

## 1. Versioned syntactic and operational contract (Ch. 7, §§48–52)

| Item | Thesis v2, exact anchor | Relation to 2020 / 2022 |
|---|---|---|
| Rays and underlying problem | **§48.7** admits coloured constructors at internal depths and recursively removes polarities from a term; **§49.27** forms one edge equation using these underlying terms after renaming each diagram occurrence | ES2020 has **prefix colours only**; ES2022 admits a larger grammar but explicitly concentrates on its prefix-only/objective fragment. A 2022 objective theorem cannot silently justify arbitrary thesis subjective interaction. |
| Diagram admissibility | **§49.16**: nonempty finite connected multigraph with a graph map, plus **per-vertex injection** `δ_v : Neigh(v) → IdRays(δ(v))`, with selected endpoints disambiguated | Strengthens ES2022 **simple ray-link** condition; aligns directionally with ES2020's **per-occurrence ray injectivity**. Not a complete proved equivalence of 2020 and thesis carriers. |
| Free rays | **§49.21** prints `free(δ):=multiset { r∈IdRays(Φ) \| deg^Φ_C(r)=0 }`, using ambient dependency-graph degree | Not equivalent to **unused ports of this diagram occurrence** (§2020 Notation 19; §2022 Notation 2.18) as printed. |
| Fusion/diagram contraction | **§49.30** introduces star fusion; **§49.33** replaces the source template indices `i,i′` with a **fresh** fused source index, includes a separate self-loop branch | ES2022 Def. 2.22 explicitly contracts over **nondeleting `Φ+φ`**. The two source operations are not definitionally identical. |
| Correctness, actualisation | **§49.34** requires the joint underlying problem to have a solution and applies a principal solution to free rays, with diagram-occurrence renamings | Actualisation needs a consistent occurrence-scoped free-ray carrier; the literal §49.21 formula makes its type/output independent of the selected edges. |
| Abstract execution | **§§49.40–49.42** takes the actualisations of all **correct saturated diagrams**, grouped as an indexed/multiset constellation, but notation is set-builder style | Output equality/witness indexing must be stated explicitly, especially for repeated equal-valued residual stars (§52.3). |
| Empty star | **§52.4** explicitly permits the empty star as information from a correct closed diagram | Girard excludes it; do not identify the empty **star** with the empty **constellation** or take the latter as equivalent to success. |
| Maximality | **§§49.22–49.23** saturation by extension of diagrams; **§52.6** contrasts Girard's subsequent removal of coloured residuals with stellar saturation allowing coloured residuals | Coloured outputs carry potentially composable information; a future contextual observation must say whether/when concealing or noise filtering applies. |

**S — loop-port incidence ambiguity:** §49.16 simultaneously allows self-loops, defines `Neigh(v)` as a set of **incident edges**, and says distinct endpoints must select distinct rays. For a loop, the two incidences of the same edge require an explicit **half-edge/dart** representation; a single `δ_v(e)` is insufficient to name both. §49.18 itself discusses this source-identity concern; §49.33 has a loop-specific contraction case. **Do not silently identify edge occurrence with its two incidences**. Existing #30 and source modules already track this. A repaired incidence datatype is a candidate, not a published theorem.

## 2. Literal contraction/actualisation mismatches: two independent small diagnostics

These tests recheck earlier #30 findings with explicitly typed occurrences. They **challenge the printed definitions**, not every reasonable repair of them.

### M1 — §49.21 contradicts the zero-edge case of §49.38

Let the source contain just one star

\[
\Phi[0]=[+a(X),-a(X),u(X)]
\]

with the complementary \(\pm a\) colours selected. Form its **one-vertex, zero-edge diagram** \(\delta\).

- **Admissibility:** the graph is nonempty, finite, connected and has no incident edges, so §49.16's per-vertex ray injection is vacuous.
- **Correctness:** the diagram has no equations, so §49.34's underlying problem has an identity solution.
- **Occurrence-local free rays:** all **three** ray positions \((v,0),(v,1),(v,2)\) are unused; evaluating an edgeless diagram should leave the three-ray star.
- **Literal §49.21:** both \(+a(X)\) and \(-a(X)\) participate in the **ambient dependency graph** and therefore have positive global dependency degree. Only \(u(X)\) has degree zero. The printed `free(δ)` evaluates to the **singleton uncoloured ray** \([u(X)]\), even though **no edge was selected**.
- **Result:** Theorem §49.38's **base case** says that zero contractions give the diagram's actualisation. Yet a zero-step operation leaves the original three-ray star while literal §§49.21, 49.34 drop its two unused matching rays.

**Independent check (not Lean):** finite degree count \((1,1,0)\) and literal occurrence-port set \(\{0,1,2\}\) versus globally isolated-port set \(\{2\}\), verified with a direct 3-ray combinatorial script. This is independent of source MGU subtleties, nested colours, convergence or proof-net interpretation.

**R — possible repair:** define **free ports per diagram occurrence and selected edge incidence**, not as an ambient degree-zero set. This repairs the *counterexample's* free-ray definition but requires separate proofs for the saturation/idempotence claims (§49.54), the output index carrier, repeated templates, and actualisation.

### M2 — §49.33 can strand a still-used source-template index

Let the source contain a single template

\[
\Phi[0]=[+a(X),-a(X),u(X)].
\]

Construct a connected **three-vertex** diagram with *three distinct occurrences* \(v_0,v_1,v_2\) **all** labelled by source template \(0\). Link

\[
(v_0,+a)\longleftrightarrow (v_1,-a),\qquad
(v_1,+a)\longleftrightarrow (v_2,-a).
\]

- **Ray injectivity:** at \(v_1\), the two edges use distinct \(+a/-a\) ports; at the endpoints, only one port is used. The source dependency graph permits repeated template occurrences (§49.18), and the diagram is connected and loop-free as a graph on occurrences.
- **Correctness:** independently renamed source variables produce the jointly solvable system \(X_0=X_1=X_2\).
- **Literal contraction:** contract the first edge joining \(v_0,v_1\). §49.33 defines \(I_{\Phi'}=I_\Phi\setminus\{i,i'\}\cup\{i_w\}\), with \(i=i'=0\) and fresh \(i_w\ne0\).
- **Failure:** the *uncontracted third vertex* \(v_2\) retains source label \(\delta'(v_2)=0\), but \(0\notin I_{\Phi'}\). Thus \(\delta'\) is **not a well-typed map to \(D[\Phi';C]\)** under the literal policy.

**Independent check (not Lean):** verified distinct ray incidences for the two links, an explicit joint unifier and the post-contraction index membership failure \(\delta'(v_2)\notin I_{\Phi'}\) in a finite three-occurrence script.

**R — possible repair:** distinguish **source template ownership from per-diagram occurrence ownership**, or choose the 2022 nondeleting source inventory as a different calculus. Neither repairs all free-ray/actualisation-value transport by itself. This example is a **direct contradiction of the claimed totality of that particular literal graph update on a correct diagram**, not a proof that no fusion operation exists.

### Why §49.38 is still open as a formal correspondence

**S — §49.37** asserts preservation of actualisation along contraction; **§49.38** claims exactly \(|E_\delta|\) contractions reach the actualised star for each correct diagram. The argument invokes confluence of **unification equations**. That ensures a relationship among solutions to equation families, **not by itself** a well-formed **graph-to-graph** contraction with surviving occurrence identities, correct free ports, and repeated-template bindings. M1 shows a problem already at \(|E|=0\), M2 at \(|E|>0\).

Existing #58 **A** targets a **source-qualified, ray-injective, objective-prefix** theorem with explicit occurrence identities and port/value preservation. That is a real mathematical target, **not** an assertion that §49.38's literal unrestricted source definition has been justified.

### Positive calibration: Figure 49.6's \(2+2\)

The source's worked multi-step star fusion for unary Peano addition applies successive MGUs and ends with \(R=4\) (PDF p. 240, Figure 49.6). An elementary independent check of the final stage confirms that the residual equation \(\operatorname{add}(2,Y,s(s(Y)))=\operatorname{add}(2,2,R)\) gives \(Y=2\) and \(R=4\). This verifies the *printed term arithmetic for that stage*, **not** the correctness of a complete source diagram, its free-ray inventory, or all repeated-recursion occurrence indexing. A full theorem needs to reproduce the intermediate graph links and port identities rather than checking only the numeral.

## 3. Subjective rays: the printed equation and exposed colours conflict (§§48.7, 49.50–49.56)

**S — recursive underlying projection:** §48.7 defines the uncoloured underlying term **recursively at all depths**, not just by stripping the outermost chosen colour. §49.27 builds the global equation problem from those fully erased terms.

**S — the author's example (§49.50):**

\[
[-f(+g(X))]+[Y,+f(Y)]\quad\leadsto\quad[+g(X)].
\]

Under the literal recursive-erasure equation,

\[
f(g(X))=f(Y),
\]

a principal **ordinary syntactic** unifier gives \(Y=g(X)\), with **neutral** \(g\), whereas the displayed outcome retains **polarised** \(+g\). Under a **new, stage-selected/outer-head erasure rule** one could instead unify \(f(+g(X))=f(Y)\) and expose \(+g(X)\), but this is a **proposed different equation semantics**, not the one printed in §48.7.

**M — logical scope of the discrepancy:** this separates the claim that a source syntactic MGU of the recursively erased equation *itself* produces the coloured substitution from the possibility of an **additional explicit colour-recovery / subjective reconstruction rule**. It does **not** rule out all such added semantics, nor establish an unconditional failure of prefix-only fusion. Existing repo [source staged-colour audit](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/girard-staged-colour-erasure-source-trace.md) and #30 already contain a stronger Lean/source qualification.

**S — §49.53:** the thesis iterates execution to obtain two copies of \([a]\) from a three-star subjective constellation, but this relies on the preceding colour-exposure interpretation. **S — §49.54/§49.55:** claims full evaluation and idempotence for **objective** cases. These should be reconstructed **after fixing the free-ray definition and source admissibility**; they cannot be exported to unrestricted nested colours.

**S — §87.2 explicitly says there is NO proper treatment of subjective rays** and calls for extended execution definitions and examples. That author admission resolves the epistemic status: subjective-ray semantics is **not a completed theorem of the thesis**.

## 4. Three different notions of execution (§§49–52)

| Execution | What the source defines | What is and is not justified |
|---|---|---|
| **Abstract** \(\operatorname{AEx}\) (§49.42) | Actualise all **correct saturated diagrams**, possibly yielding an **infinite indexed constellation** | Static mathematical definition, dependent on the exact graph, correct/free rays and output equality semantics. It is not an algorithm guaranteed to terminate. |
| **Concrete** \(\operatorname{CEx}\) (§50.6) | Build all diagram candidates incrementally, move saturated ones into the output | §50.7 says \(\operatorname{CEx}=\operatorname{AEx}\) **when concrete execution is defined**; §50.8 emphasizes **termination** and finite-output limitation. Not an unconditional total algorithm. |
| **Interactive** (§51.9) | Select a ray in interaction-space star \(\Psi[i]\), fuse with a **fresh reference star** or another **free ray of the same \(\Psi[i]\)** | Does **not** directly fuse two **distinct already-produced interaction-space stars**. Different construction orders yield duplicate outputs and subjective cases can miss an expected interaction (§§51.18–51.20). |

**S — example of a real interactive mismatch (§51.18):**

\[
\Phi=[-f(+g(X))]+[X,+f(X)]+[-g(X),+f(X),a].
\]

After one interaction, the interaction space has \([+g(X)]\) and \([-g(+g(X)),a]\). In the source's allowed two-summand interaction rule the first can meet a fresh reference star but **cannot interact directly with the second**, already-produced interaction-space star. The printed trace ends in \([a]+[-g(+g(X)),a]\) rather than the intended hyperexecution \([a]+[a]\). This is a **source-authored mismatch**, not a speculative counterexample.

**S — §51.19:** the author explicitly reports attempting occurrence-origin identifiers to filter duplicate execution histories, encountering counterexamples, and retaining whole diagrams as the workable representation. This is **evidence of an unresolved implementation/semantic equivalence question**, **not a proof that all compressed histories are mathematically impossible**.

**S — §52.3:** two different producing diagrams can contribute **two occurrences of equal-valued output**. The author gives:

\[
\operatorname{AEx}([X,+c(X)]+[-c(X)])=[X]
\]

versus an additional **distinct \([-c(X)]\) source occurrence** yielding

\[
\operatorname{AEx}([X,+c(X)]+[-c(X)]+[-c(X)])=[X]+[X].
\]

He explicitly calls it an intentional quantitative design feature **whose desirability remains unclear**. Equality of output **values** is therefore not the source's definition of equality of **producing witnesses**.

**O — output equality still unspecified enough for formalization:** distinguish (a) diagram iso class, (b) raw edge-addition history, (c) abstract output *occurrence* and (d) residual value up to \(\alpha\). The interactive method can overcount (b), whereas abstract execution apparently counts (a) and preserves (c), and evaluation can collapse (d). A candidate quotient of (b) that recovers (c) must be **proved congruent** under further interaction; author §87.2 says exact interactive duplicate counting remains unknown.

## 5. Later properties and logic: conditional, source-defined scope (§§64–70)

- **S — §64.9, Partial pre-execution:** assumes absence of relevant *shared-accessible variables* between a constellation and external context for selected colours. The proof proposes an isomorphism between **sets of correct saturated diagrams**, using contraction/actualisation to relate them. Thus it is not independent of the §49 operational definitions. The result should be tested for **witness/multiplicity preservation**, not just one equal residual.
- **S — §64.10, Confluence:** states equality of staged executions for disjoint colour families, proved by applying §64.9 with empty external constellation. It appears in **Chapter 9, "Properties of execution for objective constellations"**. Its printed theorem says "any constellation"; this scope tension should be made **explicit** rather than assumed to prove arbitrary subjective execution, especially given §87.2's admitted lack of proper subjective semantics. No global theorem verification is claimed.
- **S — §65.1–65.5:** the author says that the properties needed for linear logic do **not** arise naturally from the general chaotic stellar calculus. Additional conditions, mutual exclusion, restricted confluence, associativity and ultimately adjunction/trefoil are needed. This is a particularly clear primary-source statement of the **logical-emergence gate**.
- **S — §68.21:** for the **particular encoding of an MLL proof-structure switching**, execution finiteness corresponds to **acyclicity**, exactly one result corresponds to **connected acyclicity**, and an exact prescribed residual corresponds to the root observation. This theorem is **not** a general equivalence of all three poles on arbitrary stellar inputs.
- **S — §69.4:** explicitly distinguishes \(\perp_{\rm fin}\), \(\perp_1\) and \(\perp_R\), as in ES2022. No one pole automatically captures all notions of proof, usage, truth or validity.
- **S — §69.27/§70.19:** a *well-formed vehicle* is defined (including finiteness and binary stars), and *proof-like* relative to a selected MLL sequent additionally requires **exactly the prescribed indexed atomic addresses**. Merely being proof-like does not certify correctness: §70.20 explicitly displays a wrong axiom linking with the same required shape.
- **S — §70.21:** completeness for **MLL+MIX** under its usual interpretation and proof-like hypothesis.
- **S — §§70.24–70.26:** the author explains why the proof of the MLL+MIX completeness lemma cannot be reused directly for ordinary MLL: its arbitrary atomic-sequent base permits disconnected mix graphs. The repaired **strict interpretations** are \(\operatorname{Tests}(\vdash\Gamma)^{\perp_1}\) and \(\operatorname{Tests}(\vdash\Gamma)^{\perp_R}\) (§70.25). **Theorem §70.26** establishes ordinary **MLL completeness** for a **proof-like constellation**, a **provable MLL sequent**, and membership in one of these **strict tests-based interpretations**. This is the thesis counterpart of **ES2022 Theorem 6.14**, not a new unrestricted completeness statement.

**Interpretation:** These are substantial results for a specified **external logic-to-computation encoding**. Their source-side proof-net switching tests use MLL proof-structure formation and Danos–Regnier correctness; no general formation/substitution theory for dependent mathematical judgments is derived here.

## 6. The thesis's own boundary list (§§86–87)

**S — §86.5:** the author explicitly labels his apodictic/epidictic experiments and exponential interpretations as still **informal** sources of inspiration. No blanket formalization of Girard III–IV is asserted.

**S — §87.2 (PDF pp. 383–385):** the author expressly leaves unresolved:

1. **proper semantics for subjective rays**, including full treatment of newly exposed internal polarities;
2. **the exact count of duplicate histories** from interactive execution and when/how to recover the abstract/concrete result;
3. **formal correspondence with logic programming**;
4. **a proved faithful direct lambda-calculus encoding** (the attempted Krivine-machine simulation is not shown faithful);
5. **computationally faithful circuits** enforcing input synchronization;
6. **execution complexity and termination analysis**;
7. proof of nontrivial **exponential** constructions and the proposed exotic exponential alternatives;
8. a fully formalized **predicate calculus** (only sketched in §84).

The author is explicit that these are research problems; they should not be silently promoted to achievements because adjacent source examples exist.

## 7. Consequences for the ongoing research; precise exit questions

These are **our falsifiable proposals**, **not the thesis's proved claims**, and their priority stays in #58.

**A — operational source fidelity:** State one exact fixed calculus at a time: (i) literal 2022 **nondeleting**, simple-link graphs; (ii) thesis **template-replacing**, ray-injective graphs; or (iii) a declared **objective, occurrence-aware repair**. On the third, prove a port/value transport theorem followed by induction to a diagram's actualisation. First test M1/M2 as negative fixtures for the **literal** thesis contract. Never claim repairing one field establishes equivalence of the contracts.

**B0/B1 — composition and multiplicity:** Concretely define producing diagram iso classes, interactive histories, output occurrences and values. Ask whether a quotient of interactive histories supports a normal-form-preserving correspondence **and** contextual congruence. §51.19's practical negative attempts constrain how naive a quotient may be; they do not prove every such quotient impossible. Test all three \(\perp\) observations separately, with the §64 noninterference conditions.

**C — independent MLL oracle:** Use separately defined MLL proof structures and Danos–Regnier switchings. Check the **proof-like, provable-sequent, strict-pole** hypotheses of §70.26 explicitly. Independently implement at least one valid/invalid switching pair before comparing with stellar evaluation. Nothing here establishes unrestricted logical completeness.

**D — Synthetic foundational adequacy:** Specify a boundary abstraction \(I\), a set of admissible contexts \(T\), and an observation \(O\), then test
\[
I(\Phi)=I(\Psi)\Longrightarrow
\forall T\quad O(\Phi\uplus T)=O(\Psi\uplus T).
\]
Include witness multiplicity, variable sharing, port/resource identity and relevant internal colour state **only where the chosen observation actually depends on them**. A failure is an acceptable scientific result. **No** derivation of dependent type theory, human-intended meaning or a mathematical object editor follows automatically from the thesis's MLL results.

## Bottom line and source labels

The revised thesis consolidates an extensive, important **multiplicative interaction–logic reconstruction** and explicitly studies more forms of execution than the 2020/2022 papers. The 2026 deposit is **prose-only** relative to the 2023 mathematical content. The source also contains **literal formalization problems** in free rays, occurrence-scope/template deletion and subjective colour recovery, while openly identifying *interactive multiplicity* and general subjective execution as unsolved. These problems must be resolved or restricted **before** promoting the printed general operations to a Lean foundation.

**No source theorem has been certified in Lean by this research note.** M1/M2 are elementary **independent rechecks of existing #30 findings**. Published claims are cited as **claims**, not assumed true merely because numbered Theorem.

### Compact source page inventory

- HAL v2 edition note: PDF p. 5.
- §48.7: p. 230. §§49.16–49.23: pp. 236–239.
- §§49.27–49.38: pp. 239–244. Figure 49.6: p. 240.
- §§49.42, 49.50–49.56: pp. 245–247.
- §§50.6–50.8: pp. 251–252.
- §§51.7–51.20: pp. 254–260. §§52.1–52.6: pp. 260–261.
- §§64.9–64.10; §65.1–65.5: pp. 303–305.
- §68.21: p. 322. §§69.4, 69.27: pp. 324–329.
- §§70.19–70.26: pp. 338–340.
- §§86.5, 87.2–87.4: pp. 383–385.

**Source:** Boris Eng (2023/2026), [_An Exegesis of Transcendental Syntax_](https://hal.science/tel-04179276v2). **Earlier primary editions for comparison:** [Eng–Seiller 2020](https://arxiv.org/pdf/2007.16077v1), [Eng–Seiller 2022](https://arxiv.org/pdf/2207.08465v1). Internal source-fidelity and theorem ledgers: #30, #17, #58.
