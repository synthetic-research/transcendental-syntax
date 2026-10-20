# A total, finite, ray-linear stellar fragment whose execution is still nonassociative

**Independent mathematical study — 20 October 2026**

**Primary source:** Boris Eng and Thomas Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1) (2020), especially **Definitions 8, 10, 13, 15, 18–19, 22–25, 27, 29–30**, PDF pp. 3–7. The original PDF and **rendered PDF p. 5** were checked again for ray injectivity, saturation and correctness. This note **fixes that 2020 contract**. It does **not** silently import ES2022's weaker *simple ray-link graph*, the 2022 correct-closed-diagram convention, or the thesis's template replacement.

**Context:** [primary-literature tracker #99](https://github.com/synthetic-research/transcendental-syntax/issues/99); [canonical theorem-and-counterexample gates #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) (especially B0.3, B1.2, B1.4 and D); [earlier version comparison PR #109](https://github.com/synthetic-research/transcendental-syntax/pull/109); [2026 Isbell/linear-realisability source study PR #110](https://github.com/synthetic-research/transcendental-syntax/pull/110). **No new research-priority structure is introduced.**

**Evidence:** An **elementary general theorem** about a precisely restricted 2020 model, explicit finite counterexamples, and a reproducible **Python stdlib** enumerator for exactly that restricted model. Python was executed locally. **This is not a Lean theorem**, nor a generic first-order stellar implementation; paper-level full execution equivalence beyond the stated restricted fragment is not asserted. Counting output witnesses follows **indexed source occurrences**. Every negative result below is also robust under collapsing equal-valued output stars to a set, because the distinguishable support differs where indicated.

## 1. A nontrivial, source-compatible ground/one-port carrier

Fix a selected colour set \(A\). Let \(\mathcal F_A\) be the set of **finite indexed constellations** of **nonempty** stars such that:

1. all source rays are **ground** (no variables);
2. each star has **at most one polarized ray** selected from \(A\), and any remaining rays are **unpolarized**; there are no other active polarities;
3. duality uses ES2020 Definition 15: \(\,+a(t)\leftrightarrow-a(t)\,\) when the same ground colour/term occur;
4. diagram incidence is **ray-injective** (Definition 18); a diagram is saturated by the unrestricted extension preorder of Definition 23, and is correct **only if it has a free ray** and its equations are jointly solvable (Definition 25);
5. each source-star **occurrence** retains its identity when enumerating connected diagrams, and results are collected as indexed output occurrences (the author's Def. 13 multiset carrier). We separately compare sets of residual values where output multiplicity is ambiguous in the paper's Def. 27 notation.

Write \(N_A(\Phi)=\mathrm{Ex}^{2020}_A(\Phi)\) and define the candidate product

\[
E_A(\Phi,\Psi):=N_A(\Phi\uplus\Psi).
\]

This is exactly the kind of **execution-derived binary operation** which would have to be associative before invoking an Isbell-nucleus or linear-realisability construction with the stated 2026 abstract assumptions.

### Lemma 1 — exact diagram classification (independently proved)

For any \(\Phi\in\mathcal F_A\), **every** connected ray-injective diagram over \(\Phi\) has **one or two occurrence vertices**.

**Proof.** A star has at most one selected polarized ray, hence each diagram occurrence vertex has incident edge degree \(\le1\) by Definition 18. A finite connected undirected graph whose vertices all have degree at most one has either one vertex without an edge or two vertices joined by a single edge. A self-loop would require two complementary selected ports on the same occurrence, impossible under one-port syntax. Renaming or reuse of a source template cannot change the degree bound. \(\square\)

### Corollary 2 — exact execution formula, totality, closure and finiteness

Let source indices be \(i=1,\dots,n\), with \(S_i\) the corresponding stars.

- A one-vertex diagram at \(i\) is **saturated** exactly when **no** source star has a ground-matching complementary selected ray; in that case it contributes \(S_i\), which is correct because it is nonempty.
- A connected two-vertex diagram at \(i,j\) (\(i\ne j\)) exists exactly when the two polarized rays are ground-matching complements. It is automatically **saturated** because **both selected ports are occupied**, and its equation is solvable because those ground terms are equal.
- Such a pair contributes the star consisting of the two stars' unpolarized rays **if this residual is nonempty**. If both stars were only single polarized rays, it is a **closed diagram** and is **incorrect** under ES2020 Definition 25; it contributes **nothing**.
- There are no other connected diagrams. In particular, diagrams do **not** become longer by reusing template stars.

Consequently **\(N_A(\Phi)\) is finite** (at most \(n+\binom n2\) output occurrences, with the precise summands filtered as above), and **its output is still in \(\mathcal F_A\)**: singleton residues have at most one polarized ray; pair residues have **zero** polarized rays; the empty residual star is excluded by source correctness.

Thus **\(E_A\) is a total, closed binary operation on \(\mathcal F_A\)** and every input is strongly normalizing under ES2020 Definition 29. This is **not** the trivial operation of raw disjoint union: it genuinely consumes matching opposite ports and produces new residual stars.

### Caveat about global source indices

Two different source indices with the same one-port star **can** produce two corresponding output occurrences after interacting with a third indexed template. This follows from the indexed/multiset source carrier, though the paper's set notation for the output leaves the exact multiplicity quotient under-specified. The **support** of the negative counterexamples below differs regardless of whether one identifies equal output values. No stronger interpretation of the paper's quotient is needed for the negative claims.

## 2. Theorem 3 — even this total closed fragment is not associative

Take the three one-star constellations

\[
P=[u,+a(0)],\quad Q=[-a(0)],\quad R=[-a(0)],
\]

where \(u,0\) are unpolarized constants and the source instances \(Q,R\) have distinct identifiers.

Compute by Corollary 2:

\[
\begin{aligned}
E_A(P,Q)&=[u],\\
E_A(E_A(P,Q),R)&=[u]+[-a(0)],\\[1mm]
E_A(Q,R)&=[-a(0)]+[-a(0)],\\
E_A(P,E_A(Q,R))&=[u]+[u].
\end{aligned}
\]

The left result has a **polarized star** while the right has none. Therefore the two results differ **even modulo equality of residual values**:

\[
E_A(E_A(P,Q),R)\ne E_A(P,E_A(Q,R)).
\]

**Independent proof:** Every single-star diagram in \(P+Q\) is extendible, and their two-star diagram has exactly one free unpolarized \(u\). Both negative one-port source stars in \(Q+R\) have no complementary match and therefore each contributes an unchanged singleton star. In \(P+E_A(Q,R)\), precisely two paired diagrams can be formed and each contributes \(u\); the unmatched source singletons are not saturated. In \(E_A(P,Q)+R\), there is no active complement to \(R\), so both singleton diagrams survive. By Lemma 1 there are no additional connected diagrams to change the result. \(\square\)

**Why this does not refute Eng–Seiller 2020 Theorem 30:** its Church–Rosser theorem is **staged elimination of disjoint *sets of colours***. The triple above uses the **same active colour \(a\)** for every binary evaluation. It also violates the 2022/thesis **noninterference/unique-accessible-port** restrictions invoked in partial pre-execution and associativity. A result established under such restrictions should never be imported as an unconditional product law.

**Why this matters for the 2026 papers:** they start with a **total associative** base execution product. Even \(\mathcal F_A\)—all ground, finitely normalizing, ray-linear, one selected port per source star, no cycles—does **not** supply that axiom. A model would require a **strictly narrower compositional domain**, a different product, or a **congruence quotient** proved adequate for its intended observations.

## 3. Theorem 4 — the *full computed normal form* is not contextually sufficient

Take

\[
\Phi=[u],\qquad \Psi=[u,+a(0)]+[-a(0)].
\]

By the execution formula in Corollary 2:

\[
N_A(\Phi)=N_A(\Psi)=[u].
\]

Two different external contexts make the insufficiency visible.

**Negative-port context:** \(T_-=[-a(0)]\),

\[
N_A(\Phi\uplus T_-)=[u]+[-a(0)],\quad
N_A(\Psi\uplus T_-)=[u]+[u].
\]

So **even the support of full output values** differs after context extension.

**Positive-port context:** \(T_+=[+a(0)]\),

\[
N_A(\Phi\uplus T_+)=[u]+[+a(0)],\quad
N_A(\Psi\uplus T_+)=[u].
\]

Explanation of the second equation: In \(\Psi\uplus T_+\), one diagram pairs \([u,+a(0)]\) with the negative star, leaving \(u\). Another diagram pairs the *new* positive-only star with the negative star; that diagram is **closed** and **incorrect** under ES2020 Definition 25, so it contributes nothing. Singleton diagrams bearing an active polarized port are extendible and not saturated. Again Lemma 1 excludes any longer connected diagram.

**Consequence (a falsification of a specific candidate interface):**

\[
N_A(\Phi)=N_A(\Psi)
\quad\centernot\Longrightarrow\quad
\forall T\in\mathcal F_A,\quad N_A(\Phi\uplus T)=N_A(\Psi\uplus T).
\]

Furthermore the **one-output observation** distinguishes the positive-context cases:

\[
|N_A(\Phi\uplus T_+)|=2,\qquad |N_A(\Psi\uplus T_+)|=1.
\]

The finite-output predicate does **not** distinguish them (all inputs in this fragment terminate). The particular interface \(I=N_A\) therefore fails contextual adequacy even for the **exactly-one-output** pole. **This is an independent, named B1.2-style counterexample in the 2020 calculus, not a proof about the 2022 paper's different admissibility.**

The equality \(N_A(\Phi)=N_A(\Psi)\) is exact for the initial two states (one \([u]\) output each), so the counterexample does **not** depend on collapsing output multiplicities, choosing an underpowered output hash, or identifying distinct residual values. The issue is **information about original latent interaction possibilities lost by execution**.

## 4. A positive sufficient condition — but only for compatible triples

### Proposition 5 — globally noncompeting polarized ports

Suppose \(\Phi,\Psi,\Theta\in\mathcal F_A\) and, in the **original combined source** \(\Phi\uplus\Psi\uplus\Theta\), each *exact ground signed polarized ray* \(+a(t)\) or \(-a(t)\) occurs on **at most one source occurrence**. Thus there are **no competing possible partners**: every occurrence has **at most one** possible complementary partner, and the resulting matching graph is a disjoint union of **isolated vertices and single edges**.

Then

\[
E_A(E_A(\Phi,\Psi),\Theta)
=E_A(\Phi,E_A(\Psi,\Theta))
=N_A(\Phi\uplus\Psi\uplus\Theta)
\]

as indexed multisets of residual stars, up to the standard indistinguishability of permuted output occurrence names.

**Independent proof:** The unique source matching edges are **pairwise vertex-disjoint** (each vertex has at most one polarized port) and no original vertex can find an alternative future partner. Evaluating an internal matched pair (i) outputs its union of neutral rays if nonempty, and (ii) consumes **both** complementary polarized ports. Such an output cannot form any new match. Every unpaired source vertex is retained until its unique partner, if one exists, appears at a later stage. Hence either parenthesization performs exactly the same independent match-pairs and retains exactly the same unmatched singleton stars. A closed matched pair contributes no output in either schedule, by the same Def. 25 clause. \(\square\)

**Critical limitation:** This is a **globally scoped compatibility condition on a given triple**. It is **not** a total associative algebra on all of \(\mathcal F_A\): union of two individually admissible constellations can introduce a duplicate signed port and violate the premise. It also does **not** by itself establish a category, contextual equivalence under **arbitrary** added environments, or an Isbell model. A type/indexed domain or congruence-stable restriction remains to be constructed if this route is pursued.

## 5. Reproducible independent verification

Companion script: [ground one-port enumerator](../scripts/ground_one_port_stellar_microcheck.py). It implements precisely **Lemma 1's diagram classification** (nothing more):

- determines ground duality of two single polarized rays;
- enumerates source singleton diagrams that cannot be extended and source two-vertex diagrams with one matching link;
- requires **nonempty free residuals** for correctness;
- retains indexed duplicates in the normalized output multiset;
- checks both grouping orders, **two** external contexts and their one-output distinctions;
- enumerates **1,728 ordered triples** from a 12-star test vocabulary: **152 fail associativity**;
- among **1,052** test triples satisfying the globally noncompeting-port condition, **zero fail**.

The computations were **actually executed locally** and passed. These finite numbers **corroborate** the elementary general proofs; the mathematical conclusions do not rest on sampling. The script is **not a general solver** for ES2020, ES2022, subjective rays, occurrence-scoped MGUs or the entire constellation language.

Run: \`python scripts/ground_one_port_stellar_microcheck.py\` (no dependencies).

## 6. What this changes—and what it does not

**Strongest evidence produced:** (i) a **source-based total, closed, finite-execution fragment** with genuinely nontrivial interactions but **nonassociative execution product**; (ii) a complete normal form that **fails contextual congruence** under a concrete additional source context, distinguishable even by a one-output pole; (iii) a strictly formulated **sufficient noncompetition condition** for associativity *of compatible triples*, not for a total algebra.

**No contradiction to published conditional theorems:** ES2020 Thm. 30 only states disjoint-colour confluence. ES2022 §5 explicitly supplies a nonassociativity example for unrestricted composition; #58 tracks noninterference restrictions. This study strengthens the *minimality and observational relevance* of that failure but is not a novelty claim about nonassociativity as a whole.

**Consequences for #58 B0/B1/D:** The candidate interface \(I=N_A\) is disproved in this specified 2020 fragment; exact normal forms are insufficient as *stable future-use summaries* where contexts may expose sources consumed by earlier execution. Neither ordinary variable sharing nor cycles are necessary for failure. The next experimental target should be a **typed/partial protocol for composition**, or a **congruence-stable interface carrying matchable boundary/resource information**, and then a proof of observational sufficiency for precisely stated tests—not a new front-end/architecture design or an assumption that middle-type closure can repair the underlying failure.

**Do not claim** that all finite representations fail, or that no quotient works. An observationally complete description (for example retaining the full source) obviously exists but may be impractically large. The research question is the **least structure sufficient for valid syntactic operations and future contexts**, and whether that structure admits a nontrivial associative composition meeting the abstract 2026 papers' hypotheses.

**Status:** source-inspected definitions + general elementary proofs + executable checked finite witnesses. **No Lean build/theorem, unrestricted execution theorem, categorical construction or source equivalence is claimed.**
