# Study 16 — Alternative saturated diagrams, producing-witness multiplicity, and an exact one-port interface

**20 October 2026 · Independent source-calibrated mathematical study.** This continues Study 15 / [PR #118](https://github.com/synthetic-research/transcendental-syntax/pull/118), whose **unique-potential-partner forest guard** excluded the present phenomenon. Prior studies: [#112](https://github.com/synthetic-research/transcendental-syntax/pull/112) eager one-port failure, [#114](https://github.com/synthetic-research/transcendental-syntax/pull/114) footprint typing, [#115](https://github.com/synthetic-research/transcendental-syntax/pull/115) two-port cycles/forest, [#117](https://github.com/synthetic-research/transcendental-syntax/pull/117) shared-variable unification, [#118](https://github.com/synthetic-research/transcendental-syntax/pull/118) deferred-constraint forest.

**Primary mathematical source:** Boris Eng and Thomas Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1) (2020), **Defs. 2–5, 8, 10–13, 15–19, 22–25, 27 and 29**, PDF pp. 3–7, read directly. Def. 18 has **ray-injective**, finite connected *occurrence* diagrams. Def. 23 makes saturation **maximality among all diagrams**. Def. 25 requires a **joint unifier AND a nonempty free-ray set**, and actualises using a selected MGU on the remaining rays. The source constellations are countable **multisets of α-equivalent star templates** (Defs. 12–13). **Def. 27 prints a set/union notation for the evaluated diagrams**, creating an ambiguity about **multiple diagram witnesses with equal-valued results**. We carefully distinguish the **source's unambiguous residual-value support** from the **proposed witness-indexed output multiset**; the latter must not silently be presented as the text's literal theorem.

This is **not** a study of ES2022's relaxed simple ray-link graph, the thesis's replacing-fusion definition, general subjective execution or unrestricted dependent mathematical meaning. **#58** remains the single A/B0/B1/C/D theorem-and-counterexample authority; **#99** tracks literature/continuation; **#30** tracks source discrepancies; **#17** records actual Lean theorem provenance. **No Lean theorem is claimed.**

## 1. Three-star alternative: two *different* MGUs, two saturated diagrams

Let unary selected colour \(a\), distinct ground terms 0 and 1, neutral unary term constructor \(u\), and neutral nullary rays \(v,w\) be fixed. Consider three distinct source-star indices:

\[
A=[u(X),+a(X)],\quad B=[-a(0),v],\quad C=[-a(1),w].
\]

The variable X belongs to A's occurrence scope. Each of the potential edges is individually source-dual, since its two underlying terms unify:

- \(e_{AB}: X=0\), a diagram \(A\leftrightarrow B\), actualising to \([u(0),v]\).
- \(e_{AC}: X=1\), a diagram \(A\leftrightarrow C\), actualising to \([u(1),w]\).

**There is NO connected three-vertex diagram** under the ES2020 Definition 18: A's **single** coloured ray cannot be incident to both edges (ray injectivity). More generally, every source star in this one-port subgrammar has diagram degree ≤1, hence every connected diagram has **one or two vertices**.

Both edge diagrams are **saturated**: their two polarized ports are fully paired and neither vertex can accept another edge. Both are **correct**, since each separate one-equation system has an MGU and the free neutral ray multiset is nonempty. The singleton A/B/C diagrams are not saturated because each is extendible along a potential edge.

Hence source output **support**, on this fragment, is exactly:

\[
\operatorname{supp}\operatorname{Ex}(A+B+C)
=\{\,[u(0),v],\,[u(1),w]\,\}.
\]

**Do not merge the equations \(\{X=0,X=1\}\) into a single conjunctive store.** They belong to two **different producing diagrams**. This is different from Study 14's *two-port* path, where two different edges *can both occur within the same saturated diagram*, hence its equation store must be solved jointly.

**Proof status:** independent complete graph-exhaustion argument above, directly using the 2020 definitions, and a first-order occurs-check implementation in the companion script; **not Lean**.

## 2. The Study-15 neutral-payload quotient fails when alternatives become admissible

Let two sources have **the same source-labelled coloured ports and terms**, and differ only by moving a neutral ray \(u\) from one partner to the other:

\[
\begin{aligned}
\Phi&=[u,+a(X)]_A+[-a(0)]_B,\\
\Psi&=[+a(X)]_A+[u,-a(0)]_B .
\end{aligned}
\]

Both have the same internally forced edge \(e_{AB}\) with \(X=0\), the same unconsumed-port inventory (empty after linking), the same historical coloured-port terms and edge equations, and the same total uncoloured-ray multiset \(U=[u]\). Thus **the specific component summary constructed in Study 15** identifies their symbolic component states, even though the raw star assignments differ. Both original normal forms are exactly \([u]\).

Now add an alternative negative partner \(T=[-a(1),w]\). Under unrestricted 2020 one-port ray-injective semantics:

\[
\begin{aligned}
\operatorname{Ex}(\Phi+T)&=[u]+[u,w],\\
\operatorname{Ex}(\Psi+T)&=[u]+[w].
\end{aligned}
\]

The branch A–B produces \([u]\) in both cases; the new A–T branch carries neutral \(u\) **only in \(\Phi\)**. Distinct residual values show inequivalence even under a value-set rather than witness-multiset semantics.

**Precise negative result:** The Study-15 *reduced, componentwise combined neutral-payload representation* is **not contextually sufficient if the context class is enlarged to include competing partners**. This does **not** refute its actual theorem: Study 15 expressly **rejects** such contexts by its unique-partner guard. It demonstrates that a future alternative-aware interface must preserve at least **which raw/source-local neutral payload belongs to which original polarized port owner**, or a mathematically equivalent sufficient factorization.

## 3. Same residual *value*, different producing diagrams: a counting boundary

Take distinct source indices for the two copies of the negative template:

\[
A=[u(X),+a(X)],\quad B_1=[-a(0),v],\quad B_2=[-a(0),v].
\]

The two correct saturated two-vertex diagrams \(\delta_1=A\leftrightarrow B_1\), \(\delta_2=A\leftrightarrow B_2\) have different **source occurrences** but their actualised stars have the **same** value \([u(0),v]\).

Consequently the independently defined **witness-indexed output** has multiplicity two:

\[
\#\{\delta:\Downarrow\delta=[u(0),v]\}=2.
\]

The **value support** contains only \(\{[u(0),v]\}\).

**Source-fidelity warning:** 2020 Definitions 10/13 explicitly use multiset constellations and source occurrence indices, while **Definition 27 prints union/set-builder output**. It is **unresolved** whether source execution is intended to preserve **two** identical residual occurrences or identify them extensionally. Hence the count of **producing diagrams** is unambiguous in the present distinct-index convention, but **the canonical execution-output multiplicity is not settled by this study**. This is an instance of existing #58 **B1.0** and #30 source-fidelity questions, **not a newly proved editorial erratum**.

## 4. An exact alternative-aware witness kernel for the ONE-PORT first-order fragment

Let \(\mathcal{F}_1\) be the set of finite indexed sources whose stars are **nonempty**, contain **at most one selected polarized prefix ray** with an arbitrary **first-order term**, and otherwise carry any finite multiset of neutral rays/terms. Variables are scoped and renamed freshly for each producing occurrence; neutral rays can contain variables shared with that star's polarized port.

### Theorem 1: complete diagram classification (source-specific)

In any \(\Phi\in\mathcal{F}_1\), every **connected** ray-injective diagram has ≤2 vertices, by incident degree ≤1.

- A **one-vertex** diagram over source occurrence \(i\) is saturated iff no complementary individually matchable source ray anywhere can be added to \(i\). It is correct because its star is nonempty and its empty equation system is solvable; it contributes the unchanged star.
- A **two-vertex** diagram over **two distinct source occurrence indices \(i,j\)** exists iff their selected polarized rays have opposite signs, same active colour, and pairwise unifiable underlying terms after occurrence-scoped renaming. The diagram is automatically saturated, because both vertices' only selected ports are consumed. Its **single equation** has an MGU by construction. It contributes the substituted union of the two stars' neutral rays **only when that multiset is nonempty**; closed diagrams are excluded by 2020 Def. 25.
- No third diagram shape exists.

Thus the complete **source value-support** normal form is the union of these residuals. Under the **explicit witness-indexed refinement** a separate residual occurrence is retained for each producing singleton or pair.

There are **finitely many** witnesses: at most \(n+\binom n2\) for \(n\) source-star occurrence indices. This is **a positive source-calibrated theorem without any unique-partner, forest, or no-variables guard** in the one-port grammar. No all-different MGUs need be globally combined: each two-star witness owns its **own** MGU.

### Corollary 2: witness histogram law

Let \(m_\sigma\) be the multiplicity of an **α-normalized star template** \(\sigma\) in the source constellation. If \(\sigma\) and \(\tau\) have opposite selected signs, same colour and *pairwise* unifiable terms, then the number of source occurrence pairs realizing this template edge is

\[
m_\sigma m_\tau.
\]

Each pair produces an actualised residual \(\operatorname{res}(\sigma,\tau)\), subject to nonempty free rays, and contributes one to that residual's **witness-indexed multiplicity**. If multiple pairs have α-equivalent residuals, their counts **add**. A template with no possible complementary mate in the full source contributes \(m_\sigma\) singleton witnesses.

This is an exact **counted join of opposite-polarity source templates** (plus the unmatched singleton case). It reproduces alternative witnesses **without enumerating every individual diagram occurrence**. It must not be confused with the source's as-yet-unsettled treatment of the output multiset.

### A total associative source-template carrier — sufficient but not a new quotient

Define the **input histogram** \(H(\Phi)\) as the finitely supported map

\[
H(\Phi):\{\text{α-equivalence classes of one-port stars}\}\longrightarrow\mathbb N
\]

recording source template counts. Composition is **pointwise addition**:

\[
H(\Phi)\oplus H(\Psi)=H(\Phi+\Psi).
\]

It is a total associative commutative monoid on \(\mathcal F_1\). Define \(\operatorname{Obs}(H)\) by the pairwise-matching, singleton and weighted-residual rule above. Because \(\oplus\) retains source template terms, **neutral payload ownership**, and multiplicities, it exactly reproduces source value support (and the explicit indexed-witness refinement) after arbitrary later additions of other one-port source constellations.

**Important epistemic restraint:** This histogram is basically **the original source constellation multiset already present in ES2020 Def. 13**, modulo α-equivalence. It is **not a nontrivial new compression or type theory** and does not prove the sought minimal sufficient semantic interface. Its useful result is an exact **symbolic alternative/witness kernel** that can calculate outputs via multiplicity products and delay enumerating all individual diagram instances. Associativity here belongs to **source-template accumulation**, not to **eager stellar normal-form composition**, which Study 11 already disproved.

**There is no justification yet for discarding original port-to-neutral-payload incidence.** The preceding contextual counterexample defeats the Study-15 summary when its compatibility restriction is removed. Likewise **merely storing a scalar count of possible diagrams is insufficient** to reconstruct their different residual terms and future context behaviour.

## 5. Independently run bounded verification

The companion [\`scripts/competing_partner_witness_microcheck.py\`](../scripts/competing_partner_witness_microcheck.py) uses the Python standard library. It implements:

1. first-order terms/variables, scoped template occurrences, an **occurs-check unifier** and exact one-/two-vertex ES2020 diagram saturation;
2. an **independent indexed-source occurrence enumerator** that returns each producing witness separately;
3. an **α-normalized star-template histogram observer** that multiplies template counts for each compatible pair;
4. an α-equivalence normalizer of finite result-ray multisets for the tested grammars (enumerating permutations and consistently reindexing free variables).

**Executed locally and passed:**

- The \(X=0\) versus \(X=1\) competing partner fixture: **two distinct correct saturated diagrams, with two different residuals**.
- A source-neutral-ray relocation fixture: **same initial full normal form**, but **different future output support** when a second partner arrives.
- Duplicate-template fixture: **two distinct indexed witnesses yielding one residual value**, correctly represented by histogram multiplicity two.
- **1,500** independently generated finite source inputs (0–5 source occurrences), directly checked occurrence-wise execution == independently implemented histogram observation.
- **8,192** three-way histogram-composition tests: associativity of \(\oplus\) and equal final observations of both bracketings.

These finite computations **corroborate the elementary all-n diagram classification and histogram formulas**. They are **not Lean theorems**, generic stellar execution, a proof of the 2020 source's multiplicity convention, or evidence that the raw histogram is more economical than the already-multiset original constellation.

## 6. The genuine next theorem/counterexample

We now have a sharp division:

1. **One polarized port/star:** alternative diagrams can be completely enumerated as **singleton or pair** witnesses, with pairwise MGUs and weighted template counts. A source histogram is contextually sufficient but **only trivially**, since it retains essentially all source data.
2. **Two polarized ports/star:** a connected diagram can contain many source occurrences, cycles, shared variables and **globally** incompatible equations (Studies 13–15). A simple product of independent pair witnesses no longer captures which edges belong to the **same** diagram, whether it is saturated, or its global MGU.
3. **Original representation question:** Find a nontrivial quotient that preserves every permitted contextual observation **and** a defined witness/output multiplicity without retaining the full source constellation. This remains **open**.

**Next falsification:** retain a branching-capable source with **two polarized ports on one star**, and allow **one of those ports two alternative partners**. Verify that two different maximal connected diagrams may overlap in source templates but carry different **global** equation families; test whether a family of *componentwise constraint stores* (with witness identifiers) is sufficient and associative under explicitly bounded context growth, or whether saturation requires preserving the larger potential-link graph. Avoid a premature universal architecture claim for Synthetic.

**Research conclusion:** Alternative witnesses are a **structural phenomenon**, not merely nondeterministic choice of an MGU for one fixed equation family. The smallest rigorous case already tells us that **port-local provenance, payload incidence and witness counting** cannot all be erased if future contexts may introduce competing partners. This informs the existing #58 B1.0/B1.2/B1.5 gates without changing their priorities.
