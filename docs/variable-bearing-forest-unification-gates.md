# Study 14 — Variable-bearing forests: ray competition, joint unification, and a source-faithful compositional gate

**20 October 2026 · Independent mathematical audit/experiment · source contract: Eng–Seiller 2020**

This continues [Study 13, PR #115](https://github.com/synthetic-research/transcendental-syntax/pull/115), which established a small associative *typed* execution fragment of **ground** two-port stars, with static signed-port ownership and an acyclic source interaction graph. **Introducing first-order variables immediately invalidates two independent hypotheses that were automatic in the ground restricted fragment.**

**Primary source:** Boris Eng and Thomas Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1) (2020), **Defs. 1–5, 8, 10–13, 15–16, 18–19, 22–25, 27, 29–30**, PDF pp. 3–7. We re-read the text directly. Requested web screenshot rendering failed, so we do **not** claim new visual formula proofreading. **Every claim below is confined to the 2020 source's prefix-coloured first-order rays, occurrence-local α-renaming, connected ray-injective diagrams, structural saturation, joint equation solvability, and nonempty-free-ray correctness.** We do not silently substitute ES2022 simple-ray-link diagrams, thesis template replacement, or the paper's broader logical soundness/completeness theorems.

**Status labels:** **(S)** original source definition, **(M)** elementary mathematical result checked independently, **(C)** proposed new guard/construction, *not* a source theorem or Lean proof. The companion [Python diagnostic](../scripts/variable_forest_unification_fixture.py) implements a occurs-check first-order unifier and selected source-shaped diagrams, **not an unrestricted stellar evaluator**. It has been run locally. No Lean theorem/CI run is claimed.

**Governance:** [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) is the sole A/B0/B1/C/D research-priority and exit-gate authority; [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) tracks primary literature; #30 source fidelity; #17 Lean theorem provenance. No new roadmap or architecture refactor.

## 1. What the ground forest proof secretly used

Study 13's *ground* source graph placed one edge between precisely identical opposite-signed ground port keys. With unique signed-port ownership, **each source ray had at most one possible mate**. As a result the source graph's connected path was also a **locally ray-injective, globally solvable diagram**; no nontrivial substitution was required.

These are logically **three different conditions** once variables enter:

1. **Template-level acyclicity:** the graph whose **vertices are source star indices** and whose edges are *pairwise matchable complementary source ray positions* is a forest.
2. **Port-level noncompetition:** each **particular source ray position** appears in **at most one potential interaction edge**. This is stronger than star-level forest acyclicity; it says each candidate graph edge has a unique assigned port and matches the paper's ray-injective condition for the whole source component.
3. **Global coherence:** all source edge equations of a connected component, with star variables renamed apart **once per diagram occurrence**, are **jointly unifiable**. Pairwise matchability does **not** imply this.

The first condition alone implies neither the second nor the third. The **source's saturation preorder (§23) ranges over all diagrams, not just correct ones**: an incorrect but admissible extension can make a smaller correct diagram non-saturated. This is decisive in the second counterexample.

## 2. Counterexample M1: the forest has a ray-level fork

Let a be the selected unary colour; 0 and 1 are distinct ground nullary constructors. Take

\[
\Sigma_{\mathrm{fork}}
 =[u,+a(X)]+[-a(0)]+[-a(1)].
\]

Variables are scoped to their stars; the only variable X belongs to the first star. **Pairwise potential edges:**

\[
+a(X)\longleftrightarrow-a(0),\qquad
+a(X)\longleftrightarrow-a(1).
\]

**(M) Source template graph:** a three-vertex path, so **acyclic** and every source signed ray expression is distinct. Yet the **same occurrence ray position** +a(X) is used by the two edges, so the full two-edge path **fails 2020 Definition 18 ray injectivity**.

Each of the two **one-edge** diagrams is correct:
- left arm equation X=0, output [u];
- right arm equation X=1, output [u].

Both one-edge diagrams are **saturated**: the only selected coloured port in the central star occurrence is already consumed, and a third vertex cannot attach without reusing it. Every zero-edge singleton can be extended. Because every star has **one** selected port, a connected ray-injective diagram can have at most two vertices (the Study-11 degree argument, equally valid with variables). Thus

\[
\operatorname{Ex}^{2020}_a(\Sigma_{\mathrm{fork}})
 =[u]+[u]
\]

**when counting the two distinct producing diagrams as separate output occurrences**. The source's exact *multiplicity quotient* needs care (Defs. 13/27); even under a support-set quotient the only value is [u]. We do **not** rely on the output multiplicity for the essential structural failure.

**Staged mismatch, independent of multiplicity convention:** execute the first two templates:
\[
E([u,+a(X)],[-a(0)])=[u].
\]
Then append [-a(1)] and execute: **[u]+[-a(1)]**, whereas direct execution never outputs a residual [-a(1)] singleton (it can always be extended to a one-edge diagram). Hence associative composition of stage-normal-forms fails *even as residual-value support*.

**Why the old guard fails:** unique **literal signed source-port strings** and an **acyclic template graph** do not ensure unique mates under **first-order unification**. A future guard must use *matchability degree of source ray positions*, not equality of their raw printed keys.

## 3. Counterexample M2: port-unique tree with an inconsistent joint problem

Fix two selected unary colours a,b and three stars:

\[
\begin{aligned}
P&=[u,+a(0)],\\
Q&=[-a(X),v,+b(X)],\\
R&=[-b(1),w].
\end{aligned}
\]

There are **exactly** two potential links, with **distinct source ray positions**:

\[
P\;\xleftrightarrow{\ a\ }\;Q\;\xleftrightarrow{\ b\ }\;R.
\]

Every port has at most one potential mate. This is a finite acyclic template graph and a fully **ray-injective** three-vertex path. The two edge equations are **individually solvable**:

\[
\underbrace{a(0)=a(X)}_{X=0},
\qquad
\underbrace{b(X)=b(1)}_{X=1}.
\]

**(M) Their conjunction is not solvable** (0 and 1 are different constructors). The **whole path** is therefore an **incorrect diagram** by Definition 25, although it has **three free neutral rays** u,v,w and is structurally saturated.

**Crucial saturation analysis:** any proper connected subpath has a free selected port with an attachable neighbouring template. The extension exists as a **diagram**, even if the resulting full path is **incorrect**. Thus no proper correct diagram is saturated. The acyclic/unique-mate incidence means repeating a source template along a path would force a forbidden backtrack/reuse of a ray. Consequently

\[
\operatorname{Ex}^{2020}_{\{a,b\}}(P+Q+R)=\varnothing
\quad\text{(empty constellation, not one empty star).}
\]

But two staged groupings produce:

\[
\begin{aligned}
E(E(P,Q),R)
 &= [u,v,+b(0)] + [-b(1),w],\\
E(P,E(Q,R))
 &= [u,+a(0)] + [-a(1),v,w].
\end{aligned}
\]

Both are **nonempty, different from the direct execution and from each other**. They cannot fuse further: +b(0) does not unify with -b(1), and +a(0) does not unify with -a(1).

The source thus gives a **nonassociativity and failure-of-direct-staging result** even though the **source potential-interaction graph is a forest** and **every port has a unique potential partner**. This is **not** a contradiction to 2020 Theorem 30: its colour-staging theorem is about **disjoint active-colour elimination** of a fixed source. Here a **binary constellation-composition law** is being tested, with saturation recalculated against different constellations. More importantly, the full source is **globally inconsistent**, which any proposed typed compositional fragment would need to detect or reject.

**Key distinction:** a saturated structurally permitted but incorrect *full path* can suppress otherwise correct shorter diagrams. Dropping the failing path's equations from the interface alters which results future executions count.

## 4. Positive calibration and why scoped variable sharing matters

Replace R's -b(1) with -b(0). Then both equations imply X=0, the complete path is correct and saturated, and all three execution schedules produce **[u,v,w]**.

A stronger positive fixture includes live variables in neutral rays:

\[
P'=[u(Y),+a(Y)],\qquad
Q'=[-a(X),v(X),+b(X)],\qquad
R'=[-b(0),w].
\]

Variables X and Y are distinct **star-scoped** variables. The whole problem

\[
Y=X,\quad X=0
\]

has an MGU, and full execution yields \([u(0),v(0),w]\). Applying the first MGU and then the second gives the same result in either order. This is **one restricted positive control**, not general first-order confluence.

**(M) Eight-parameter check:** with \(P=[u,+a(i)]\), \(Q=[-a(X),v,+b(Z)]\), \(R=[-b(j),w]\), \(i,j\in\{0,1\}\), choose either **Z=X** (shared scoped variable) or **Z=Y** (fresh independent variable). A standalone first-order MGU diagnostic checks:

- **6 coherent cases**: the global full-path diagram is correct and both stage orders yield [u,v,w].
- **2 incoherent cases**: only when **Z=X and i≠j**; no global MGU exists, while both staged computations are nonempty and unequal.

This isolates the **same-variable dependency across two rays** as the source of global inconsistency. A per-ray matchability boolean matrix contains neither that dependency nor the resulting global unifier constraint.

## 5. General positive structural theorem: a forest + ray-unique incidence classifies saturation

The next statement is an **independent elementary result about the source graph**, not a statement that its nonempty results are necessarily correct.

### Proposition (M, source-qualified)

For a finite ES2020 source constellation whose **full potential-interaction multigraph** G has **no cycles** and in which each **source ray position** participates in **at most one** potential edge:

1. every connected, ray-injective diagram is isomorphic (over its indexed source template labels) to a **connected subtree** of G;
2. every saturated connected diagram is the **entire connected component** of G (with each source star template appearing at most once);
3. a component contributes an actualised output star **if and only if** its **jointly scoped edge-equation family has a unifier** and the component has **a nonempty free-ray inventory**.

**Proof outline:** A ray-injective diagram maps by a locally injective edge-labelled graph map into G: no two diagram edges incident at one source occurrence can project to the same source ray position, and the single-mate assumption means they cannot project to the same source graph edge. If two vertices in the diagram mapped to the same source vertex, the unique connecting path between them would project to a **nontrivial closed, nonbacktracking walk in the forest**, impossible. Therefore source-template vertices do not repeat, and the image is a connected subtree. A proper connected subtree has an attachable source edge, giving a valid strict extension; only a whole component is saturated. Correctness and actualisation are then **exactly** Definition 25's global MGU and free-ray clauses. \(\square\)

**Consequences:** The forest-incidence restrictions bound **the diagrams**, but do **not** imply **correctness** of their full components. A new third premise—**global solvability**—is necessary for the earlier “one output per component” theorem from the ground case.

This theorem should be formalized with source-labelled diagram isomorphism and source-variable α-renaming explicit. It makes **no unconditional statement** about arbitrary stellar diagrams, where the full source graph has cycles, multiple mates or unbounded source-template reuse.

## 6. What is now required for a variable-bearing compositional interface

**(C — research proposal, not proved):** A candidate variable-bearing analogue of Study 13's \((S,N)\) should account for:

1. **Occurrence-indexed port ownership:** distinct source ray positions and their **first-order term patterns**, modulo explicit **star-local α-renaming**, not merely colour/sign/name inventory.
2. **Potential-match graph and resource competition:** enforce **≤1 potential mate per port position**, not only source-template acyclicity.
3. **Scoped global equation constraints:** evaluate the joint problem on each **full source component**, or keep a sound **constraint summary/principal solution**. If unification fails, treat this as a separate **typing/protocol conflict**, not as a successful empty constellation.
4. **Residual output and evidence:** preserve remaining free-port identities, substituted terms, indexed producing diagrams, and a defined α/witness quotient.
5. **Context-stability:** show that after composing with any *admissible* external source, the strengthened guard recognizes exactly the same legal/illegal cases and the output normal form agrees with **direct ES2020** execution.

The additional guard “all component equations have a joint unifier” is **not an ordinary predicate of the raw graph's topology**; the counterexample witnesses its independence. A precise proof must show how substitutions can be staged without losing the original candidate-link and saturation information. In particular, do not merely re-run matchability on the **already substituted residual**: the M2 fixture shows that a previously possible **source-level b-link** can become non-matchable *after* prematurely enforcing X=0. A guard using only the current residual graph would accept the staged pair that the full source rejects.

### Source versus proposed typing discipline

The original ES2020 execution does **not** reject a globally inconsistent constellation as *ill-typed*: it defines its execution via all saturated **correct** diagrams and may return the empty constellation. Turning global inconsistency into a fatal ownership/constraint conflict is a **new restriction for a typed associative fragment**, not a correction to the paper's definition.

Under the strengthened guard, an associative algebra still requires a mathematically well-defined **quotient and congruence theorem**. The fact that standard first-order MGUs compose when the **entire problem is solvable** is encouraging, but does not alone prove that the **port inventory, residual witnesses, or future context domain** can be reconstructed from a compact interface.

## 7. Reproducibility and next gate

**Companion executed fixture:** \`python scripts/variable_forest_unification_fixture.py\`; stdlib only. It:

- uses an explicit first-order term structure with star-local variable renaming;
- computes principal solutions with occurs check on selected diagrams;
- confirms the **fork's two one-edge correct results** and ray-injectivity failure of the combined path;
- checks the **jointly inconsistent** two-edge path, separate one-edge solvability and nonmatching staged residuals;
- compares the **8 coherent/incoherent parameter fixtures** and both grouping orders.

The finite program does **not** enumerate arbitrary repeated-template diagrams; the independent forest structural proof rules those out **in the specified class**. **No Lean build, new Lean theorem, proof of full general source translation, or general Isbell type interpretation claimed.**

**Next test (existing #58 B0/B1.2/B1.5 and A):** construct a **constraint-carrying** residual interface for the three-star variable-bearing source **which preserves the source potential edge inventory** through staged substitutions. Test (a) whether it rejects both fork and joint-clash cases; (b) whether it composes the positive scoped \(Y=X=0\) path correctly; and (c) whether *different original sources with the same interface* remain observationally indistinguishable under every declared legal context. Prove or falsify **the quotient's congruence**, rather than merely checking first-order unification success.

**Scientific conclusion:** Ground forest compositionality required two hidden assumptions: *port-disjoint potential matches* and *global consistency*. First-order substitution separates them sharply. The required invariant for future use is at least a combination of **resource incidence and context-scoped equations**, not graph acyclicity and output normal form alone.
