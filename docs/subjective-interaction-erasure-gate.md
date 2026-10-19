# Subjective stellar execution: a polarity-erasure separation and a source-defined alternative

> **LATEST RESEARCH CORRECTION (19 October 2026; supersedes earlier E/P/H classification):** See [the corrected unification/orientation audit](subjective-fusion-rule-disambiguation.md). Eng's Appendix B.2.1 *Open* rule for compatible heads computes the thesis's §49.50 output `+g(X)`; no third independent head-only calculus is needed. The two **orientations** `r=op(s)` and `s=op(r)` give distinct substitutions on the selected one-edge fixture, because `op(θ(t)) ≠ θ(op(t))` for coloured variable images. The one-edge pointwise-compatible **post-substitution** witness instead gives `-g(X)`. Source duality's existential symmetry does not make those chosen MGUs interchangeable. Any counterexample here is **operation-relative** and does not by itself refute Eng's intended thesis contraction. 


> **IMPORTANT SOURCE CORRECTION (19 October 2026):** This note isolates what **erased-MGU** fusion cannot determine, and accurately describes the thesis's separately presented *iterated/hyperexecution* and *interactive execution*. But its erasure-separation proposition is **not** a calculus-independent counterexample to the thesis's **intended subjective fusion**. The source §49.50 one-edge example exposes `+g(X)`, while ordinary erased and pointwise opposite-ray substitutions give `g(X)` and `-g(X)`, respectively. See the [three-way source-rule disambiguation](subjective-fusion-rule-disambiguation.md). The paired example's residual-duality verdicts **depend on the chosen reduction**; do not infer they hold for every coloured lifting.


**19 October 2026 · standalone mathematical research note for PR #26 · not a new Lean-checked proof**

## Primary-source scope

Direct source inspection:

- Boris Eng and Thomas Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System* (2022), arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465): **Definition 2.2 and the ensuing explicit prefix-colour scope restriction (PDF p. 9)**; Definition 2.11 (PDF p. 11), Definition 2.21 (PDF p. 14), Definitions 2.22–2.23 (PDF p. 15), and §7 (PDF p. 58). The paper's grammar admits internal colours but says that **only prefix-coloured rays are used in the work itself**.
- Boris Eng, [*An exegesis of transcendental syntax*, revised HAL v2 (March 2026)](https://hal.science/tel-04179276v2), **the project's uploaded 443-page PDF**, Chapter 7, §§47.4, 48.2–48.10, 49.7, 49.16, 49.27, 49.30–49.38, **50.7–50.8 and 51.1–51.20** (PDF pp. 228–231, 234–244, 251–260), and §52.1–52.6 (PDF pp. 260–261).

The statements called *proposition* below are **new mathematical deductions from selected source definitions**, *not* text claimed to appear as published propositions. No implementation or model's semantics is imported as proof of primary-source fidelity.

## 1. Source correction: the thesis already separates dynamic subjective execution

The thesis explicitly distinguishes **three** modes of stellar execution:

1. **Abstract execution (§49):** all correct saturated diagrams are mathematically enumerated and actualised; not an effective enumeration procedure.
2. **Concrete execution (§50):** incrementally constructs the diagrams and evaluates saturated ones. Theorem 50.7 equates it with abstract execution **when concrete execution is defined**; §50.8 stresses termination and finiteness limits.
3. **Interactive execution (§51):** incrementally fuses active stars, rather than first constructing graph diagrams. §51.2 says it loses graph identity, so equivalent diagram-building histories may yield duplicate outputs; it is **not** simply another presentation of exactly the same indexed results.

More decisively, **§51.17 directly addresses internal polarities**: interactive execution can dynamically expose/unlock internally coloured rays so that they can interact, unlike fixed abstract/concrete diagrams. **§51.18** gives a concrete failure of the proposed interaction strategy to faithfully simulate the desired *hyperexecution*; allowing two interaction-space stars to interact is offered as a remedy in that example, not a general correctness theorem. **§51.19** reports unsuccessful attempts to recover diagram identities by attaching occurrence/provenance identifiers to rays; retaining the whole diagram structure was the workable way to distinguish histories. **§51.16's stated relation is conditional on defined concrete execution and permits redundant occurrences.**

Thus, **the source itself warns that subjective interactions, diagram structure and execution multiplicity cannot all be conflated**. Our use of a static diagram-fusion counterexample must not be presented as a disproof of all dynamic stellar computation; the thesis treats dynamic interaction as a different, only partially related mechanism.

## 2. A paired erasure test: identical underlying input, opposite residual-duality verdicts

Define neutral constant \`g\`, its polarised signed variants \`+g\`, \`−g\`, unary bases \`f,h\` with opposite signed variants, and independent source stars/vertices:

\`\`\`text
A       := [+f(X), +h(X), g]
B       := [g, -f(-g)]

C_good  := [-h(g)]
C_bad   := [-h(-g)]
\`\`\`

For either initial constellation \`Φ_good:=A+B+C_good\` or \`Φ_bad:=A+B+C_bad\`, take the **same labelled three-vertex path** with edges \`e_f\` connecting \`A[0]\` to \`B[1]\`, and \`e_h\` connecting \`A[1]\` to \`C[0]\`. Use all signed colours as selected; choose the same independent vertex variable scopes. No repeated templates, ray reuse, parallel edges or original self-loops occur. The selected endpoints even have different local position numbers on each edge.

**(a) Identical erasures.** Writing \`E\` for recursive polarity erasure (2022 Definition 2.2; thesis §48.7), we have

\[
 E(\Phi_{\mathrm{good}})=E(\Phi_{\mathrm{bad}}):
 \quad A=[f(X),h(X),g],\;B=[g,f(g)],\;C=[h(g)].
\]

Both initial selected edges exist by the 2022 opposite-ray Definition 2.11:

- \`+f(X)\` is dual to \`−f(−g)\` via the independent matching substitution \`X↦+g\`.
- \`+h(X)\` is dual to \`−h(g)\` via \`X↦g\`, and to \`−h(−g)\` via \`X↦+g\`.

Consequently, **both initial dependency graphs have the same two available polarised links** and the fixed paths are structurally admissible under the 2022 simple-link condition; their corresponding per-vertex occurrence-port assignments also satisfy the thesis's stated non-loop ray-injectivity and distinct-endpoint checks. This does **not** claim that every thesis notation convention is already formally reconciled.

**(b) Identical underlying equations and principal solution.** Both diagrams have exactly the same independently scoped uncoloured equations,

\[
P(\delta)=\{f(X)=f(g),\quad h(X)=h(g)\}.
\]

Hence both are **correct** according to the 2022 Definition 2.23 / thesis §49.34 solvability predicate. The first selected edge \`e_f\` has ordinary principal erased unifier \(\mu=\{X\mapsto g\}\).

**(c) Opposite residual verdicts.** Follow the selected-edge fusion's **literal** ray deletion and substitution, preserving the remaining \`e_h\` connection to the third source star:

- **Good:** retained pair \`+h(g)\` and \`−h(g)\`; it **is dual** (its polarity-opposite equation is \`h(g)=h(g)\`).
- **Bad:** retained pair \`+h(g)\` and \`−h(−g)\`; it is **not dual** (its opposite equation would require \`g=+g\` between distinct ground symbols).

Every erased term, original graph incidence, chosen erased-MGU, and underlying solvability judgment is equal in the two tests, yet **the validity of the retained coloured dependency edge differs**.

### Proposition (failure of factorisation through polarity erasure)

Let \(\mathrm{ValidResidualLink}_e(\Phi,\delta)\) assert whether the surviving link \`e_h\` after the *literal* selected-edge erased-MGU fusion is a valid 2022 Definition 2.11 dependency link. There is **no function** of only the erased constellation, its selected labelled incidence graph, and its selected-edge erased-MGU which computes \(\mathrm{ValidResidualLink}_e\) for **all** general nested-colour source constellations.

**Proof.** Those three inputs coincide for \(\Phi_{\rm good}\) and \(\Phi_{\rm bad}\) while the truth value differs. \(\square\)

This is **not** a no-go theorem against any algorithm using the full coloured source rays. It pinpoints a *loss of discriminating information at the erased interface*. It is also not a proof that the 2022 MLL results are wrong: **the paper expressly restricts its working fragment to prefix-coloured rays** (PDF p. 9).

### A further noteworthy asymmetry

The **bad** constellation's two original coloured links actually admit **one simultaneous coloured duality witness**, \(\tau(X)=+g\); the **good** constellation's original two opposite-ray equations cannot be satisfied by the same single substitution (the \`f\` edge forces \`X=+g\`, whereas the \`h\` edge forces \`X=g\`). Nevertheless it is the **good** source that remains a valid linked diagram after applying the *erased* MGU. Therefore **the existence of a global coloured witness is neither a sufficient criterion for this reduction's closure nor a useful surrogate for its actual principal erased substitution**. This result is about the given reduction/observable; it does not imply joint-colour coherence is irrelevant for another explicitly defined calculus.

### Independent verification level

The two concrete cases and the required equalities/inequalities were checked with a small immutable free-term constructor evaluation in this research session (recursive \`op\`, \`erase\`, and simultaneous variable substitution). The proof above is elementary on paper; **no new Lean formalisation or proof of a complete source diagram-contraction type is claimed**.

## 3. Why a 'coloured lift' is a mathematical change, not a patch to the unifier

Let \(\mu(X)=g\) be the ordinary principal solution of the erased \`f(X)=f(g)\`. In the bad constellation, the proposed \(\tau(X)=+g\) makes the original **coloured** selected and retained links compatible via polarity inversion, and satisfies \(\,E(\tau(X))=\mu(X)\). But \(\tau\) itself is **not** a substitution solution of the erased syntactic equation:

\[
\tau(f(X))=f(+g)\ne f(g)=\tau(f(g)).
\]

Thus 'lift the MGU to colours' is **not** replacing the source's \(\mu\) by another ordinary unifier. It replaces the substitution notion or introduces a second constrained relation. If the mathematical meaning of actualisation in Definition 2.23 / §49.34 depends on \(\mu\), replacing it with \(\tau\) changes the residual star content and demands a **new observational-adequacy proof**.

Potential research direction (not a sourced rule): define a constrained lift problem over \((\mu,\mathsf{polarity\ constraints})\), whose solutions \(\tau\) obey \(E\circ\tau=\mu\circ E\) **on the relevant variable images** and preserve specified compatibility constraints. Existence is not guaranteed by erased solvability (the earlier incoherent path in [the preceding note](thesis-fusion-three-vertex-path.md) already separates the two). Multiple lifts also require a specified result-equivalence/observation; they cannot be silently declared the same actualisation.

## 4. Objective fragment: exact algebraic stability boundary

For **objective** rays \(\pm f(t_1,\ldots,t_n)\) whose arguments are uncoloured, and for **neutral-term substitutions**, the entire polarity-sensitive matching condition factors through the head polarity plus ordinary unification of the underlying arguments. In particular:

> **Conditional objective residual-duality lemma.** If a finite correct objective-source diagram has a principal neutral substitution \(\mu\) for a selected underlying edge equation, the remaining source edge ports are faithfully transported, and the full erased problem admits a solution \(\sigma=\rho\mu\), then every surviving edge with complementary fixed outer heads stays *individually matchable*: \(\rho\) witnesses unifiability of the new neutral arguments.

The argument uses principal-solution factorisation to transfer the **global erased solution** to the residual equations, rather than falsely asserting every arbitrary substitution preserves duality. The head-colour and argument-language restrictions matter. This is **algebraic conditional stability**, not a complete source fusion, saturation or execution theorem. Eng–Seiller's 2022 paper explicitly works in precisely this **prefix-coloured** setting, while admitting subjective terms syntactically as a planned extension.

The paired separation in §2 shows why one cannot delete those hypotheses for general subjective rays.

## 5. The logical and architectural research decision

The primary source suggests a more refined comparison than 'objective restriction versus implement subjective fusion':

| Path | Primary-source support | New mathematical obligation | What it does **not** establish |
| --- | --- | --- | --- |
| **Objective abstract/concrete execution** | 2022 PDF p. 9 and thesis §§49–50 | Finish source-valid graph fusion/actualisation, domain and loop conventions | Complete subjective computation |
| **Subjective interactive execution** | Thesis **§51.17–§51.20** acknowledges dynamic newly unlocked polarities and trace/provenance issues | Give an exact observable relation to an independently specified **hyperexecution**; show soundness or counterexample; include space-space interactions if justified | Equivalence to abstract or concrete execution (the thesis explicitly denies this in general) |
| **Coloured lift of erased solving** | **Proposed by this research, not present as a source rule** | Specify term/constraint solver, solution identity, nonexistence outcomes and coloured actualisation adequacy | An interpretation of the published Definition 2.22 by mere substitution |
| **Pure erasure-driven fusion** | Source uses erased equations for correctness and MGU | **Obstructed** as a total oracle of residual-link validity for general subjective rays by §2 | Validity of every coloured dependency graph |

**Research inference for Synthetic:** There is no reason to make one of these calculi the canonical mathematics-editor object model yet. What survives is a stronger, falsifiable hypothesis: **the state necessary to preserve valid mathematical interaction must retain exactly the semantic distinctions which affect future interactions, even if an economical uncoloured projection suffices for some computations.** In the pair above, those distinctions are internal polarities. In Eng's §51.19, they include diagram history/identity under interactive execution. A notation or document substrate that discards such distinctions would need an explicit, proven recovery/adequacy mechanism.

## 6. Remaining primary-source questions, retained from PR #23

- Source-version and quotient conventions; repeated templates; global versus per-diagram free rays; self-loop incidence and fresh-template domain typing; exact-step/edge multiplicity; complete diagram fusion and actualisation; execution and observational orthogonality **remain open** as listed in [PR #25](https://github.com/synthetic-research/transcendental-syntax/pull/25).
- A **new, focused source question**: the thesis's §51.18 mentions *hyperexecution* as the semantic behaviour interactive execution should emulate, but this note has **not** established its independent full formal definition or source-level comparison theorem. Locate Girard's relevant treatment and its later verification/corrections before claiming interactive adequacy.
- We have **not** shown a universal impossibility of representing subjective execution with bounded additional state, nor that the objective fragment suffices for the full transcendental-syntax research programme.

The hyperexecution definition has now been located and analysed below. The remaining next task is a source-faithful **operational adequacy test against the source-defined abstract/hyperexecution observations**, not rediscovery of the definition or revival of earlier finite models.


## 7. Further primary-text resolution: hyperexecution is defined in §49, not merely gestured at in §51

After writing the initial note, I read the thesis's **§§49.50–49.61 (PDF pp. 246–249)** directly. This resolves the previously stated *locate hyperexecution's definition* task.

**§49.50 gives the two mechanisms of internal polarity:**
- **exposure:** the fusion of \`[-f(+g(X))]\` with \`[X,+f(X)]\` turns the formerly unpolarised free ray \`X\` into a newly polarised ray \`+g(X)\`;
- **synchronisation:** using that unlocked ray requires a prior \`f\`-coloured interaction, so the internal colour acts as a staging dependency.

**§49.51 explains an expressivity limit of fixed diagram evaluation:** the abstract one-pass result can expose *new* matchable rays which were not linked in its original dependency graph. It presents the source constellation

\`\`\`text
[-f(+g(X))] + [X,+f(X)] + [-g(X),+f(X),a].
\`\`\`

**§§49.52–49.53 define and exemplify *iterated execution* and *hyperexecution*.** Repeated execution can reincorporate appropriate source stars; the example has first-stage output \`[+g(X)] + [-g(+g(X)),a]\` (variables of the two stars are α-renamed independently) and eventually the two outputs \`[a] + [a]\` after the second stage. This is a **source-given example**, not an independent proof of correctness for every subjective constellation.

**§49.54, Proposition *Objective full evaluation*, and §49.55, Corollary *Idempotence of abstract execution*:** for objective constellations, the thesis states that full objective evaluation leaves no further internally matchable pairs and that \`AEx_C(AEx_C(Φ))=AEx_C(Φ)\`. The stated proofs use the paper's own meanings of source-free rays and saturation; **our earlier source-fidelity concerns in §49.21 and §49.33 remain**. We should cite these as *published claims*, not independently repaired theorems.

**§§49.56–49.58:** establish a stability/idempotence barrier **conditional on** the iterated sequence reaching a fixed point. **§49.59 poses** whether every constellation stabilises at some finite stage; **§§49.60–49.61 explicitly give a proposed negative example** where fresh interactions continue to appear. The author's formulation in §§49.59–49.61 should be reported in this order: the question is stated, then a non-stabilisation example is supplied, rather than treating it as an unqualified still-open conjecture.

**§51.17–51.19 then compare this hyperexecution with interactive execution:** internal polarity unlocking is possible within the latter but the first interactive strategy fails to combine already generated results, as §51.18 shows; simply attaching provenance/ray IDs does not generally recover the missing full diagram history.

### Crucial logical separation: definition versus operation versus extension

These three source-defined objects must remain distinct:

| Layer | Thesis definition or claim | Dependence on §49.33 graph fusion |
| --- | --- | --- |
| **Denotational/abstract** | \`AEx\` (§49.42): actualise all **correct saturated diagrams** | **Not required for the *definition*.** Requires valid diagram and actualisation predicates, whose own ambiguities are separately audited |
| **Operational diagram contraction** | §§49.30–49.38: compute a diagram's actualisation by successive edge fusions, preserving a valid residual diagram | **Exactly the gate** challenged by our objective/subjective coloured-link example |
| **Iterated/hyperexecution** | §49.52: iterate \`AEx\` with selected old-star reinsertion to capture newly unlocked interactions; defined at a finite fixed point | **Depends on \`AEx\` as a mathematical input**, not on a new proof that the §49.33 operational contractions always produce well-formed diagrams |
| **Interactive execution** | §51.9–§51.10: run local active-star interactions, possibly producing redundant histories | Not proved equivalent to subjective hyperexecution; §51.18 explicitly exposes a mismatch |

Thus a defect in the *operational graph-contraction theorem* **does not automatically invalidate the mathematical definition of abstract or hyperexecution**. Nor does the existence of that abstract definition establish a valid operational implementation for subjective rays.

### Scope and next task after actually finding the primary hyperexecution passage

The forward research question is now precise: **can we give a source-faithful operational semantics for the \`§49.52\` iterated/hyperexecution observation**, distinguishing (1) fresh internal-polarity links, (2) reintroduced template copies, (3) distinct output multiplicities \`[a]+[a]\`, and (4) cases where no finite fixed point exists, **without falsely claiming equivalence to the initial §51.9 interactive strategy**?

The §49.53 and §51.18 examples should be our first cross-checks, *followed by* a theorem or counterexample relating two explicitly selected semantics. The thesis's evidence supports neither a universal terminating subjective evaluator nor a universally sufficient finite provenance tag.

**No new implementation is selected by this reading.**
