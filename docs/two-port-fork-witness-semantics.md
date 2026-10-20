# Study 17 — Alternative multi-edge diagrams, joint unifiers, and a factored witness kernel

**20 October 2026 · independent source-qualified mathematical result and finite experiment**

**Primary calculus:** Boris Eng and Thomas Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1), 2020, especially **Definitions 2–5, 8, 10–13, 15–19, 22–25, 27 and 29**. Original 24-page arXiv source inspected directly. The definitions require **finite connected ray-injective occurrence diagrams**, **structural saturation among all diagrams**, **joint first-order unification**, and a **nonempty free-ray inventory** for correctness. Do not import ES2022's simple-ray-link or correct-closed-diagram calculus. The paper's Definition 27 uses set/union notation despite the indexed multiset of source stars: this audit carefully distinguishes **source-producing diagrams, witness-indexed outputs, and support of output values**.

**Research continuity:** Study 14 [PR #117](https://github.com/synthetic-research/transcendental-syntax/pull/117) established globally inconsistent equations on a unique-link variable-bearing path; Study 15 [PR #118](https://github.com/synthetic-research/transcendental-syntax/pull/118) retained equations and historical ports to obtain **symbolic associative composition under a unique-partner forest guard**; Study 16 [PR #121](https://github.com/synthetic-research/transcendental-syntax/pull/121) showed competing alternatives for a **single** polarized port and an exact one-port pair-witness rule. Study 17 tests a **two-port hub with independent partner alternatives**; distinct maximal multi-edge diagrams now have distinct **joint** equation families.

[#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) remains the sole A/B0/B1/C/D theorem/exit-gate priority authority; [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) is the literature/study record; [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) is the source-fidelity ledger and [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) governs **actually Lean-checked** theorem provenance. **No Lean theorem is claimed here.**

## 1. A finite source grammar whose diagram family can be completely classified

Fix unary selected colours a,b, finitely many distinct ground constants k, and the **one** central source template

\[
H=[u(X),+a(X),+b(X)].
\]

Take indexed occurrences from two leaf families,

\[
A_i=[-a(k_i),v_i],\qquad
B_j=[-b(l_j),w_j],
\]

where all v_i and w_j are unpolarized nullary rays, source occurrence IDs are distinct, and \(X\) is **one shared variable inside the hub**. No leaf contains a second coloured port; there are **no** other source stars and no second hub in the fixed theorem. Source variables are independently renamed for each producing hub occurrence; the leaves' terms are ground.

**Lemma 1 — exact topology of connected ray-injective diagrams.**

- Every non-singleton diagram contains an occurrence of H, since a-leaves cannot directly match b-leaves and all leaf ports are negative.
- A leaf diagram vertex has degree ≤1 by source ray injectivity and one-port syntax; H has degree ≤2, with one a-edge and one b-edge at most. An a-edge and another a-edge cannot coexist at H because they would reuse the **same** +a ray. Likewise for b.
- A finite connected diagram **cannot contain two different occurrences of H**, even though source templates can be reused: any path between them would have to enter and leave a degree-one leaf vertex, violating ray injectivity. An H self-loop is impossible because all its coloured ports are positive.
- Therefore connected diagrams are: a singleton H, a singleton leaf, H+A_i, H+B_j, or **H+A_i+B_j**, where each selected edge is to a distinct leaf family.

This fully exhausts the source occurrence semantics **without assuming the source templates may be used only once**. Their reuse is impossible *for connected diagrams in this restricted grammar* by the degree argument, not by a new limitation inserted into the source.

**Lemma 2 — saturatedness, if both leaf families are nonempty.**

Suppose \(m=\#\{A_i\}>0\) and \(n=\#\{B_j\}>0\). Every singleton diagram can be extended through a fresh occurrence of an eligible opposite port; H+A_i can be extended by some B_j; H+B_j can be extended by some A_i. The only saturated connected diagrams are exactly

\[
\delta_{ij}=H\text{--}A_i\quad\text{and}\quad H\text{--}B_j,
\qquad 1\le i\le m,\; 1\le j\le n,
\]

with **both** edges present in one connected three-vertex diagram. There are precisely **mn** distinct occurrence-labelled saturated diagrams (up to vertex relabelling).

This counts **maximal diagrams, including globally incorrect ones**. The possibility of *extending* the current diagram is structural and uses **individual edge matchability**; it does **not** require the added diagram's full equation family to remain jointly solvable. The maximal branches \(\delta_{ij}\) have both hub ports occupied, so neither can be extended by an additional fresh template occurrence.

If one leaf family is empty, saturated diagrams have the hub paired with one leaf of the remaining family; the other hub port remains free. If both leaf families are empty, H is a saturated singleton. If the hub is absent, all leaves are isolated saturated singleton diagrams.

## 2. Joint unification is evaluated *per alternative diagram*, not across alternatives

For a saturated three-vertex \(\delta_{ij}\), the occurrence-scoped equation family is

\[
P(\delta_{ij})=\{X_H=k_i,\ X_H=l_j\}.
\]

Since k_i and l_j are ground constants, this system is solvable **iff** \(k_i=l_j\). If it is solvable, the unpaired rays are the neutral rays \(u(X_H),v_i,w_j\), and actualisation gives

\[
\Downarrow\delta_{ij}=[u(k_i),v_i,w_j].
\]

Otherwise the saturated diagram is **incorrect** and contributes no output. Therefore

\[
\#\{\text{correct saturated diagrams}\}
=\sum_k m_a(k)m_b(k),
\]

where \(m_a(k)=\#\{i:k_i=k\}\) and \(m_b(k)=\#\{j:l_j=k\}\).

**Concrete 2×2 source:**

\[
A_0=[-a(0),v_0],\;
A_1=[-a(1),v_1],\;
B_0=[-b(0),w_0],\;
B_1=[-b(1),w_1].
\]

There are **four saturated connected diagrams**; \(H,A_0,B_0\) and \(H,A_1,B_1\) are correct, whereas the two off-diagonal branches are incorrect. The two residual values are \([u(0),v_0,w_0]\) and \([u(1),v_1,w_1]\).

**Important distinction from Study 14:** A two-port path with *one* possible partner per port puts its two equations in **one** saturated diagram. Here each port has **alternative** partners and each **particular** diagram selects one from each family. It would be mathematically wrong to conjoin all equations from **all potential source links** into a single global store. The right unification formula has an **existential/disjunctive choice of producing diagram**, followed by a **conjunctive joint unifier within that diagram**.

## 3. Witness multiplicity and equal output values

For a ground k, let \(m_a(k,v)\) count indexed a-leaves carrying neutral payload v and similarly \(m_b(k,w)\) count b-leaves. In the explicitly **witness-indexed** refinement, the multiplicity of the residual value \([u(k),v,w]\) is

\[
\operatorname{wt}([u(k),v,w])
=\sum_{(i,j)\text{ producing that value}}
1
=m_a(k,v)m_b(k,w),
\]

with an additional sum if multiple payload descriptions have equal ray multiset values.

**Distinct-index duplicate example:** two A occurrences \([-a(0),v]\) and three B occurrences \([-b(0),w]\) yield **six** distinct saturated correct producing diagrams but just **one** residual value \([u(0),v,w]\). This factor \(2\times3\) was independently checked by enumerating all six distinct source edge choices.

**Source-fidelity warning:** ES2020 explicitly defines source constellations and source stars as **multisets**, but Def. 27 prints a set/union comprehension over actualisations. The **existence and separate identities** of six source diagrams are mathematically clear here; whether the source's final execution object stores **six copies** of the same value or an extensional singleton is **not resolved by this experiment**. We therefore report BOTH:

1. the **value-support result**, invariant under quotienting equal residuals;
2. the explicit **diagram-indexed witness-count refinement**, which counts six and is a *proposed*, not silently source-mandated, output carrier.

This directly informs #58 **B1.0** and the existing #30 source-format question, without adding a new purported erratum.

## 4. A revealing contextual failure: new source alternatives resurrect successful witnesses

Let the *initial* source contain

\[
\Phi_0=H+A_0+B_1,\qquad k(A_0)=0,\;l(B_1)=1.
\]

Its **only** saturated diagram requires \(X=0\) and \(X=1\), so it is globally incorrect and

\[
\operatorname{Ex}(\Phi_0)=\varnothing
\]

(the empty **constellation**, not a one-empty-star normal form).

Now add two new source stars \(T=A_1+B_0\), with k(A_1)=1 and l(B_0)=0. In the enlarged source, the previous inconsistent branch remains **incorrect**; it has not been "repaired." But new **distinct maximal diagrams** exist. The complete family now has four saturated candidates and two correct actualisations:

\[
\operatorname{supp}\operatorname{Ex}(\Phi_0+T)
=\{[u(0),v_0,w_0],\,[u(1),v_1,w_1]\}.
\]

This is a concrete failure of \(\operatorname{Ex}\)-only history for future context use. In particular \(\operatorname{Ex}(\Phi_0)=\operatorname{Ex}(\varnothing)=\varnothing\), but for the same T, \(\operatorname{Ex}(\varnothing+T)\) is just the pair of **unmatched singleton negative stars** A_1+B_0, with different residual support.

**Scientific interpretation:** recording only currently **correct** saturated diagrams and their residuals is insufficient, because a later source context may introduce alternative *structural* diagrams even though it cannot make the old inconsistent diagram solvable. Preserving the **potential edge/port ownership and alternative choices** is necessary for this enlarged context language.

This **does not** contradict the Study-15 theorem, which intentionally **rejects** contexts introducing competing partners; it falsifies an attempted extension of its single-component constraint summary to unconstrained alternatives.

## 5. A positive *factored* choice-and-constraint representation

The complete diagram-witness family has \(mn\) members, but the restricted source permits an exact **factorization** instead of eagerly materializing them.

Represent the source by

\[
K(\Phi)=(h,\ A,\ B),
\]

where h records whether the unique fixed-shape hub is present and A,B are **finite counted tables** of a- and b-leaf templates, each keyed by \((k,\text{neutral payload})\). Source ID multiplicities are added rather than treating equal templates as one. The hub's shape \(H=[u(X),+a(X),+b(X)]\) is fixed **by this fragment**, not a universal graph primitive.

**Composition** \(K(\Phi)\oplus K(\Psi)\) is the pointwise sum of leaf-template counts plus union of an optional unique hub. If two separate hubs are supplied, return a **new absorbing conflict state** \(\bot\) (a protocol rejection, not an actual stellar output). This is a **total associative and commutative monoid** on the generated table states plus \(\bot\). Its identity has no hub or leaves.

**Observation** \(\operatorname{Obs}(K)\) is computed from the tables **after source composition**:

- **With hub, both A and B nonempty:** for each common ground value k and payloads (v,w), output \([u(k),v,w]\) with count \(m_a(k,v)m_b(k,w)\). Off-diagonal choice pairs are saturated but **incorrect**.
- **With hub and only A nonempty:** each A choice contributes \([u(k),+b(k),v]\), including its unconsumed positive b-port. Symmetrically for B only, output \([u(k),+a(k),w]\).
- **With hub and no leaves:** H is an unmatched saturated singleton, retaining its original variable-bearing rays.
- **Without hub:** all leaf stars remain unmatched singleton outputs.

These cases exhaust the connected diagrams in §1. The observer can separately compute (a) the **mn structural candidate count**, (b) the **jointly correct count**, (c) the **value-support multiset** and (d) the **proposed witness-indexed multiplicity**. The symbolic tables never prematurely eliminate a candidate based on an old finite context's unsatisfiable constraint set.

### Theorem 3: source observation and contextual sufficiency, in this fixed protocol

Let \(\mathcal H\) denote the finite source sublanguage with **at most one H template occurrence**, any finite indexed A/B ground leaves, and no other source shapes. For each raw source \(\Phi\in\mathcal H\),

\[
\operatorname{Obs}(K(\Phi))
=
\operatorname{Ex}^{2020}(\Phi)
\]

**at the level of residual-value support**, using the exact source occurrence diagram classification. At the level of producing-witness multiplicities, the equality holds for the **explicit indexed-witness refinement** (not necessarily the source's literal Def. 27 carrier).

For any \(\Phi,\Psi\in\mathcal H\) with \(K(\Phi)=K(\Psi)\), any context \(T\in\mathcal H\) whose combined source has **at most one hub** satisfies

\[
\operatorname{Obs}(K(\Phi)\oplus K(T))
=
\operatorname{Obs}(K(\Psi)\oplus K(T)),
\]

including exact witness-indexed **counts** of produced residual values under the defined refinement. If the context introduces an extra hub to either, both yield the same explicit conflict \(\bot\). This is a **contextual congruence for a deliberately narrow source language**; it is not a theorem about all externally permitted ES2020 contexts.

**Critical limit:** \(K\) is **essentially an α-template source multiset specialized into two counted choice tables plus a fixed hub shape**. It compresses *diagram enumeration* (mn individual cases) by a relational/counting join, but it is **not established to be a genuinely smaller contextually sufficient abstraction of the source syntax**. It does not support arbitrary variable-bearing leaves, multiple hubs, cyclic source diagrams, arbitrary coloured programs, or proof-theoretic logical judgments.

**Generalization hazard:** With additional coloured ports or nontrivial variable-bearing leaf terms, source-compatible diagram families may have multiple overlaps and global MGUs. Mere equality of ground values k will be insufficient; one needs a **constraint-carrying relational join** and a precise output-witness quotient.

## 6. Independent executable finite verification

Companion **[\`scripts/two_port_alternative_witness_microcheck.py\`](../scripts/two_port_alternative_witness_microcheck.py)**, Python standard library only, was created and **executed locally**.

The script uses **two logically separate observers**:

1. an explicit **source-occurrence connected diagram search** for diagram edge subsets, ray injectivity and structural saturation, followed by separate global equation consistency;
2. a **factored counted-template join** with separate formulas for the hub/empty-family boundary cases; this does **not** enumerate individual producing diagrams.

**Successful locally executed checks:**

- **2×2 cross-constraint test:** four saturated diagrams, **two** correct and **two** incorrect; exactly the two diagonal residuals.
- **Resurrection test:** one initially incorrect saturated diagram, empty output; adding alternatives yields four saturated, two correct outputs.
- **2×3 duplicate witnesses:** **six** distinct producing diagrams yield **one** residual value (witness count six, value-support count one).
- **1,800** independently generated source cases (including zero-hub and missing-side cases) matched exactly between occurrence-diagram enumeration and counted-table observation, including the number of saturated and incorrect diagrams.
- **3,375** triple compositions among 15 generated states (including conflict) were associative, with identical final observations under both bracketings.

The source-level Lemmas 1–2 and counted-join Theorem 3 have independent finite-graph/first-order arguments above. The bounded Python checks corroborate them; **no Lean proof, unrestricted source equivalence or proof of source Def. 27's multiplicity interpretation is claimed**.

## 7. Precise next falsification

A two-port fork with one fixed hub and ground leaves admits a **simple, exact factorization**. The next genuinely discriminating case should lift **one** restriction at a time:

1. Give **two distinct hub occurrences** an eligible interface while retaining one-port leaves, creating **overlapping multi-edge diagram hypotheses** in which a leaf can be used by different hubs in different witnesses (but not by two edges within the same diagram).
2. Or permit **variable-bearing leaf terms** whose unifiers constrain other parts of the source diagram; compare **a factorized constraint relation** against explicit source diagram enumeration rather than merely checking k-equality.
3. Require an explicitly fixed output equivalence and context class **before** attempting compression. Test whether a candidate observation-minimizing quotient really loses no distinctions in future contexts, including currently inconsistent options that may become reachable through new alternatives.

**Conclusion:** The first useful distinction is **conjunction within a chosen diagram** versus **disjunction across alternative diagram witnesses**. That distinction admits a counted relational representation on a fixed hub/leaf fragment, but this factorization does **not yet prove** that the original source constellation can be replaced with a substantially smaller semantic object, or that Synthetic's general mathematical syntax follows.
