# Study 14 — A unification obstruction to the forest-guarded stellar interface

**20 October 2026 · independently checked mathematical counterexample · existing research tracker #58**

**Primary calculus:** Boris Eng and Thomas Seiller, [Stellar Resolution: Multiplicatives](https://arxiv.org/pdf/2007.16077v1) (2020), **Defs. 2–6 and 8, 10–13, 15–19, 22–29**, PDF pp. 3–6. The original text and **rendered primary-source PDF p. 5** were checked again during this study. We use **ray-injective, finite connected source-occurrence diagrams**, independent variable renaming per occurrence, first-order matching and joint MGUs, source-graph maximal **saturation**, and the paper's requirement that a **correct** diagram have at least one free ray. No ES2022 simple-ray-link semantics, no subjective coloured term syntax, and no assumption of universal 2020 binary associativity is imported.

**Context:** [Study 11 / PR #112](https://github.com/synthetic-research/transcendental-syntax/pull/112) found nonassociativity in a ground one-port calculus. [Study 12 / PR #114](https://github.com/synthetic-research/transcendental-syntax/pull/114) built an associative typed one-port footprint interface. [Study 13 / PR #115](https://github.com/synthetic-research/transcendental-syntax/pull/115) showed infinite two-port execution cycles and provided a **ground, forest-guarded, ownership-indexed** positive fragment. This study **tests the attempted extension to variables**. [Issue #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) remains the sole A/B0/B1/C/D research-priority and exit-gate authority; [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) tracks source literature, [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) source-fidelity defects, and [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) independently proved Lean statements.

**Proof-status discipline:** This is an **elementary mathematical counterexample** supported by a locally run, scoped **first-order unification** and finite forest-component evaluator. It is **not a Lean theorem** and does **not** establish any source-wide execution property. The restricted evaluator is exact for the present path-shaped examples by the source-specific graph argument below, not a universal arbitrary stellar solver.

## 1. The proposed generalization being falsified

Study 13's *ground* typed interface had the shape

\[
I(\Phi)=(S(\Phi),N(\Phi))
\]

where S is the immutable inventory of all original **signed ground ports** and N is the exact indexed-multiset stellar normal form. Composition was allowed when ownership inventories were disjoint and the potential-interaction graph remained a forest. The intended law was:

\[
I(\Phi)\star I(\Psi)=I(\Phi\uplus\Psi),\qquad
N(\Phi\uplus\Psi)=N\bigl(N(\Phi)\uplus N(\Psi)\bigr)
\]

for guarded source unions. The latter holds in the **ground unique-match forest fragment** proved in Study 13, but the following witness disproves its **naive variable-bearing extension** even with an unchanged three-vertex tree topology and no competing link per ray.

To lift the guard, temporarily call a port **eligible** if its signed colour and underlying **first-order term** can be dualized by source Definition 15's matching/unification relation. Form the initial source-template **potential-link multigraph**, and require it to be a forest, with each source port in at most one possible link. This is a **proposed extension**, not a source-defined theorem; in particular, a raw syntactic signed term is **not** a sufficient static ownership key in general.

## 2. A three-vertex path with pairwise-solvable but globally-inconsistent equations

Choose distinct ground constants 0 and 1, two unary selected colours a and b, and two neutral rays u and v. Form the **finite three-template** constellation:

\[
L=[u,+a(0)],\quad
C=[-a(X),+b(X)],\quad
R=[-b(1),v].
\]

The central X is **one variable shared by both rays of the SAME star**. Source variables are local to star occurrences, so its two uses are renamed to the same fresh \(X_C\); variables in other star occurrences are renamed apart.

The complete potential matching graph is **exactly** the path L--a--C--b--R:

- The a-edge is individually admissible, with principal equation \(a(0)=a(X_C)\), i.e. \(X_C=0\).
- The b-edge is individually admissible, with principal equation \(b(X_C)=b(1)\), i.e. \(X_C=1\).
- The edges use **distinct ray positions** of C, so ray injectivity is satisfied; there is no source cycle, no duplicated polarized port, and no other possible partner.

**Lemma 1 (diagram exhaustion):** All connected ray-injective diagrams over these templates are source-labelled **subpaths** of this three-vertex path; source-template repetition is impossible.

**Proof.** At either leaf source template, there is one matching port, so an occurrence cannot have degree greater than 1. At a central template occurrence, there are only the two different a/b port positions, each with one possible source link. A diagram that repeated a source template would give a nonbacktracking closed walk in the finite source tree. Every closed walk in a tree must backtrack, which would reuse the same local source ray at a turning occurrence and violate ray injectivity (Def. 18). Thus no source vertex repeats and only singleton/edge/full-path diagrams exist. Every proper subpath has an unused potential port allowing extension by a new occurrence, **regardless of whether the extended global equation system is solvable**. So the **only saturated connected diagram** is the full three-vertex path. \(\square\)

**Lemma 2 (actual full-source result):** The only saturated diagram is **incorrect**.

**Proof.** Its joint underlying problem is

\[
P(\delta)=\{a(0)=a(X_C),\ b(X_C)=b(1)\}.
\]

The free rays u and v survive, so the free-ray criterion holds, but first-order unification would require \(0=X_C=1\). Distinct nullary symbols do not unify. Hence the saturated diagram is incorrect. The correct proper subpaths are **not saturated**. Therefore the full ES2020 normal form, on this exact finite source, is **the empty constellation**:

\[
N(L\uplus C\uplus R)=\varnothing .
\]
\(\square\)

**Crucial point:** The contradiction is at **joint solvability of all selected diagram equations**, not a mismatch in individual ray duality. Source Definitions 23/25 deliberately distinguish saturation of diagrams (a graph-maximality condition) from correctness (global unification plus nonempty free rays). Declaring only *correct* extensions eligible would change the paper's literal saturation contract.

## 3. The two staged executions disagree with simultaneous execution and each other

Compute first on the two-star adjacent fragments, using independently scoped variables:

\[
N(L\uplus C)=[u,+b(0)],\qquad
N(C\uplus R)=[-a(1),v].
\]

Each two-star fragment is one correct saturated ray-injective diagram; its single equation has an MGU and its nonempty residual is correctly substituted.

**Left first:**

\[
N(N(L\uplus C)\uplus R)
=[u,+b(0)]+[-b(1),v].
\]

Because \(b(0)\) and \(b(1)\) are no longer matchable, the two stars are isolated saturated singleton diagrams.

**Right first:**

\[
N(L\uplus N(C\uplus R))
=[u,+a(0)]+[-a(1),v].
\]

Again the remaining opposite heads have incompatible ground arguments, so the two singleton stars survive.

**Independent theorem-level conclusion for this fixed source (not Lean):**

\[
\boxed{
N(N(L\uplus C)\uplus R)\ \ne\
N(L\uplus C\uplus R)\ \ne\
N(L\uplus N(C\uplus R))
}
\]

and the **two staged results differ from each other**, even as sets of residual values.

Thus **ownership and forest topology alone do not preserve compositional actualisation when variables are shared across ports**. In particular, the Study-13 law \(N(N(\Phi)\uplus N(\Psi))=N(\Phi\uplus\Psi)\) cannot be exported to this variable-bearing path just by upgrading the port-matching predicate to first-order matchability.

This **does not refute** the source's **disjoint-colour** Theorem 30. Here the same set of colours is used on repeated binary execution and the unification-related noninterference conditions needed in later 2022/thesis partial pre-execution analyses are **not met**. The failure is a falsification of **our proposed generalization**.

### A cardinality-distinguishing control

Add a disconnected neutral-only star \(W=[w]\). Direct execution has **one** output, \([w]\), since the original three-vertex path contributes nothing. Executing L+C first and then R+W has **three** outputs, the two incompatible coloured singleton residuals plus [w].

This witnesses a difference in **exactly-one-output cardinality**, if one chooses that as an independent observation on the **2020** calculus. It is **not** a claimed literal application of ES2022 Definition 5.1 to ES2020's different carrier.

## 4. Why the phenomenon is precisely a shared-variable constraint

Two controls independently distinguish the mechanism.

**Control A — compatible endpoint.** Replace R by \(R_0=[-b(0),v]\). Then both equations require \(X_C=0\). They have a common MGU, and

\[
N(L\uplus C\uplus R_0)
=N(N(L\uplus C)\uplus R_0)
=N(L\uplus N(C\uplus R_0))
=[u,v].
\]

**Control B — independent variables.** Replace the central star by \(C'=[-a(X),+b(Y)]\), with \(X,Y\) independent **inside the same star**. Then the joint equation system \(X=0,Y=1\) is solvable and the direct result is [u,v]. No cross-port equality constraint forces the two ground endpoints to agree.

**Bounded matrix:** For the 3x3 endpoint choices \(L_i=[u,+a(i)]\) and \(R_j=[-b(j),v]\), with \(i,j\in\{0,1,2\}\), the shared-X central star gives **six inconsistent** full paths (i≠j) and **three consistent** paths (i=j). The X/Y-independent central star gives **nine consistent** paths. A **scoped occurs-check unifier** independently checked all 18 cases.

The positive control proves the failure is not inherent in *three-star paths*; it is caused by **constraints whose variables cross an interaction boundary**.

## 5. A necessary direction for a repaired interface: delayed symbolic constraints

Suppose the intermediate object formed from L+C is **not** immediately reduced to the substituted star \([u,+b(0)]\). Instead retain a **symbolic open port** \(+b(X_C)\) and the equation store

\[
\Gamma=\{X_C=0\}.
\]

When R arrives, the pre-substitution symbolic port can still match \(-b(1)\), and the combined store becomes

\[
\Gamma'=\{X_C=0,\ X_C=1\}.
\]

This store has no solution, correctly predicting that the complete source path contributes **no result**. With R_0, the combined store is consistent, yielding [u,v]. The companion script tests both.

**This is a positive *calculation of one deferred-constraint strategy*, not an established compositional semantics for all variable-bearing stellar graphs.** It does not yet settle:

- how to choose an initially possible edge when there are multiple alternatives for a single port;
- how saturation and correctness interact if added edge equations later become inconsistent;
- how variable scopes and chosen MGUs are transported over merged diagrams;
- which constraints can be existentially eliminated without changing future **link existence** or output multiplicity;
- whether the resulting symbolic interface is **minimal**, admits a nontrivial contextual quotient, and supports a total/partial **associative** product compatible with original source execution.

A simple **equation set alone** is not obviously sufficient: future link formation depends on which **pre-substitution boundary port** generated the equation and on resource incidences. In general a candidate interface needs **scoped boundary terms + accumulated constraints + port/link provenance** (or a provably equivalent abstraction).

### Elementary fixed-diagram lemma (not a general execution theorem)

For a **fixed occurrence-indexed diagram with a fixed edge family**, equation accumulation by union is associative, and the existence/nonexistence of a joint first-order unifier is independent of the order in which those equations are collected. This is the safe positive statement. It does **not** imply that evaluating and replacing intermediate stars preserves the graph of *which future edges may exist*, precisely what the counterexample refutes.

## 6. Reproducible independent verification

Companion [script](../scripts/variable_forest_stellar_microcheck.py) is a **stdlib-only** first-order unifier and forest-component check over the named restricted source.

The locally executed checks establish:

1. all potential links and source-occurrence scopes in the three-template path;
2. direct execution **empty** for the inconsistent \(X=0,X=1\) path;
3. left-first output **two** and right-first output **two**, with distinct ray values; calculations of both staged executions use the **same evaluator**, not manually assumed substitutions;
4. the compatible R_0 result **[u,v]** under both execution orders;
5. the **1-versus-3** output-count variant after adjoining [w];
6. the **3x3** shared-variable versus independent-variable control (6 versus 0 inconsistent cases);
7. the deferred equation store both rejects \(X=0,X=1\) and accepts \(X=0,X=0\).

The forest evaluator is exact **only because the potential graph here is one path with at most one partner per ray**; the proof in §2 justifies completeness of the diagram list. It is **not** a general engine for arbitrary ES2020 diagrams, ES2022 relaxed simple links, nested subjective colours or the project Lean formalization. **No Lean theorem, GitHub CI build or complete source-proof verification is claimed.**

## 7. Research decision (within the existing #58 order)

**Falsified:** naive extension of the Study 13 ground **footprint + already-substituted normal form** interface to a variable-bearing three-star forest. This is a precise **operational and contextual composition** obstruction even without graph cycles, repeated templates in selected diagrams or duplicate output witnesses.

**Supported, narrowly:** **deferring the elimination of scope-linked equations and symbolic open ports** handles this test. A future A2/B0/B1 theorem should compare an explicitly typed **symbolic component interface** against direct full-diagram execution under given context restrictions, with a proof of both **link discovery** and **joint-MGU** preservation, not merely equality of term substitutions after a fixed diagram has been chosen.

**Next falsification:** test a four-star path with one centre variable appearing on **three** rays (or with a functional term occurrence) and separately test a branched finite tree with **two competing possible partners for one ray**. The latter may invalidate a single-component constraint store even when the accumulated equations are individually unifiable: the interface must account for **alternative source diagrams and witness multiplicity**, not just consistency.

**Bottom line:** forest topology controls **where** edges might connect, but first-order unification controls **which combinations of edges can actually coexist**. Reifying one of those without the other is not a sufficient compositional mathematical interface.
