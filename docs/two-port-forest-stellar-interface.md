# Study 13: two-port stellar execution, unbounded cycles, and a forest-guarded associative interface

**20 October 2026 — independent source-calibrated theorem and counterexample**

**Primary source:** Eng and Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/abs/2007.16077), arXiv:2007.16077v1 (2020), Definitions 8/10/13/15/18–19/22–25/27/29. **The following mathematics fixes that 2020 graph contract.** In particular diagrams are finite connected **ray-injective** graphs, source stars may be reused in arbitrarily many **diagram occurrences**, correct diagrams have a solvable underlying edge problem and **at least one free ray**, and saturated means maximal among diagrams.

This study does **not** formalize the ES2022 **simple ray-link** grammar, subjective rays, non-ground unification, arbitrary stellar programs, or a general type-theoretic foundation. There is a **new ownership and forest guard**; those guards are **our research construction**, not assertions in Eng–Seiller.

Prior results: [Study 11 / PR #112](https://github.com/synthetic-research/transcendental-syntax/pull/112) proved nonassociativity in a closed, terminating one-polarized-port fragment; [Study 12 / PR #114](https://github.com/synthetic-research/transcendental-syntax/pull/114) provided an associative **footprint-indexed** interface when each star has at most one selected port. [Issue #58](https://github.com/synthetic-research/transcendental-syntax/issues/58) is the sole canonical theorem/decision-gate tracker. [Issue #99](https://github.com/synthetic-research/transcendental-syntax/issues/99) tracks literature. Do not infer new Lean proof provenance (#17) or invent a new source erratum (#30).

## 1. The failure: two polarized ports admit arbitrarily large saturated cycles

Fix ground, distinct selected colours a and b, and **two** source templates

\[
A=[u,+a(0),+b(0)],\qquad
B=[v,-a(0),-b(0)]
\]

where u,v are unpolarized ground rays. **Every exact signed ground source port occurs only once in the source**: S={+a(0),+b(0),−a(0),−b(0)}. Each template has **two** polarized ports and no repeated signed port.

For any integer n≥2, use **n fresh diagram occurrences A_i and n fresh diagram occurrences B_i** and connect:

- a-link: A_i(+a(0)) to B_i(−a(0));
- b-link: A_i(+b(0)) to B_(i+1 modulo n)(−b(0)).

The resulting graph is a **connected 2n-cycle** (for n=2 a four-cycle), with each of its 2n vertices having two incidences on **distinct ports**. Therefore it is **ray-injective** under the 2020 Definition 18.

Each ground edge equation is of the form a(0)=a(0) or b(0)=b(0), hence the joint unification problem is solvable. All colored ports are consumed and **no further diagram extension is possible**; the diagram is saturated. The 2n unpolarized u/v rays remain free, hence the diagram is **correct** under Definition 25. Its actualised output is **one star with n copies of u and n copies of v**, and the arity grows with n.

Thus **execution outputs infinitely many distinguishable residual stars**. ES2020 Definition 29's strong-normalization predicate **fails**, despite:

1. all terms **ground**;
2. only **two** polarized ports per star;
3. **one source occurrence** of each exact signed port;
4. every selected diagram link using a distinct port and a trivially solvable equation.

**This is a full infinite-family mathematical counterexample**, not an extrapolation from checking only finitely many n. The script checks the cycle incidence construction explicitly for n=2..9; the modulo-n formula and degree/arity argument prove the claim for all n≥2.

**Crucial lesson:** **uniqueness of source port names does not imply uniqueness of their diagram occurrences**. Source ownership cannot by itself prevent cyclic reuse. The one-port proof's degree≤1 exhaustion does **not** generalize to degree≤2.

## 2. A smaller positive fragment: ground source interaction forests

Choose the **same** ground two-polarized-port-per-star grammar, finite indexed source constellations, nonempty source stars and the **same 2020 ray-injective diagrams**. Impose two NEW *raw-source typing* conditions:

- **Ownership:** every exact signed ground port key appears in the indexed raw source **at most once**.
- **Acyclicity:** form the finite **source template interaction multigraph** G(Φ): one vertex per source-star index; one edge for every pair of source-port positions with complementary sign, colour and ground argument. This graph must be a **forest**. A loop (two opposite ports on the same template) or two parallel edges between the same templates counts as a cycle; neither is permitted.

With each source star containing **≤2** selected polarized ports, G(Φ) has vertex degree≤2, so each component is an isolated vertex or a **finite path**.

### Lemma 1 — locally injective diagrams cannot wind around a source path

Any connected ray-injective 2020 diagram δ over such a source projects into G(Φ) as a **locally injective graph walk**: at each diagram occurrence, different incident edges use distinct source ray positions. Since each exact source ray has **a unique potential complementary source port** under ownership typing, those incident edge positions correspond to **different source graph edges**.

A walk in a **tree** that repeats a source vertex must backtrack over an edge. At the turning occurrence, the diagram would then need to use the **same ray position twice**, contrary to ray injectivity. Therefore a connected diagram over G(Φ) cannot visit a template twice. Its image is a subpath of **one component** of G(Φ), with the exact copied port-edge identities.

A **proper** subpath can be extended toward a neighboring source template by a fresh star occurrence, so is not saturated. A **complete component path** cannot be extended by a compatible port and is saturated.

**Conclusion:** modulo the paper's usual graph-isomorphism/output-occurrence convention, each connected source path component contributes exactly **one saturated diagram**. Its actualisation consists of the source component's rays **not consumed by the internal source graph links**, and contributes **one residual output star if and only if that multiset is nonempty**. If no rays remain, the closed diagram is *incorrect* by ES2020 Def. 25 and contributes nothing.

**Important output caveat:** This is source-qualified and works with **indexed source occurrences modulo diagram graph isomorphism**. The 2020 source's output set/multiset notation needs formal quotient disambiguation, especially for equal-valued outputs from distinct components. Here the proposed contract counts **one output occurrence per nonempty source component**, even if values coincide. This correspondence is **a mathematical reconstruction to verify formally**, not a published theorem with the chosen quotient already proved.

### Positive three-star test

\[
P=[u,+a(0)],\quad Q=[-a(0),v,+b(0)],\quad R=[-b(0),w].
\]

The source interaction graph is P−Q−R, a **tree**. The exact residual is a single unpolarized star

\[
N(P\uplus Q\uplus R)=[u,v,w].
\]

Both groupings consume the same a and b edges and give that residual; intermediate results preserve the other open port in the same star. This was checked by a standalone finite path/component evaluator (not Lean).

## 3. Composition on immutable ownership footprints plus residual components

Let F be the set of **internally well-owned source forests** in §2. Write **N(Φ)** for the source-calibrated complete path-component normalizer from Lemma 1. Every nonempty result star has ≤2 polarized ports. Define the interface

\[
I(\Phi)=(S(\Phi),\,N(\Phi)),
\]

where **S(Φ)** is the immutable set of *all original exact signed port keys*, including those consumed by previous reductions, and N(Φ) is an indexed multiset of **residual component stars**. N can identify different source partitions of the same neutral resources.

For generated interface states \(x=(S_x,N_x)\), \(y=(S_y,N_y)\), a **new, source-guarded partial product** is allowed exactly when:

1. \(S_x\cap S_y=\varnothing\) (no duplicate signed source ownership);
2. the template interaction multigraph on the **visible residual component stars** \(N_x\uplus N_y\) is still **acyclic**.

For legal compositions define

\[
x\star y=(S_x\cup S_y,\;N(N_x\uplus N_y)).
\]

No source-dependent hidden graph API is postulated: the residual component star retains *all unmatched signed boundary ports* of its tree component. Matched/consumed port identities remain in S but cannot acquire new partners without violating the ownership rule.

### Lemma 2 — forest paths admit lossless compositional contraction

For \(\Phi,\Psi\in F\) with **disjoint S**:

- Any cross-source link in G(Φ⊎Ψ) must connect **unmatched boundary ports** of two source components, hence is visible as a link in G(N(Φ)⊎N(Ψ)).
- A source component with no residual star is **closed**, has no unmatched coloured port, and cannot take part in a new cross-source link.
- Contracting the already-consumed **internal forest edges** of G(Φ) and G(Ψ) identifies each source component with its surviving residual boundary. **Graph cycle existence is preserved** under contracting forest edges: a new cross-boundary cycle is present before contraction iff present in the quotient component graph, counting parallel edges as cycles.
- When the combined source graph is still a forest, each full path component's surviving ray multiset is exactly the union of prior component residuals minus newly matched cross-source port pairs. This is **independent of grouping/order**, with one output occurrence per nonempty resulting connected component.

Thus when the complete raw union remains a forest:

\[
I(\Phi)\star I(\Psi)=I(\Phi\uplus\Psi).
\]

If a new cycle would be formed, both the **direct raw-source forest guard** and the **residual-component forest guard** reject it. This gives an *exact* source-to-typed embedding **for the specified guarded fragment**, not for arbitrary ES2020 execution.

### Theorem 3 — partial associativity and totalization

The forest-guarded partial product is commutative, has empty identity and is associative in its partial sense. For any three sources the complete raw union is legal **iff** it has (a) unique signed owners and (b) acyclic source interaction graph.

Both conditions are **hereditary under taking subcollections** and **monotone under adding source occurrences**. Thus if any pair is already invalid, the complete triple is invalid; if the complete triple is valid, every intermediate product is valid and equals the direct full-source interface by Lemma 2.

Add a distinct absorbing **conflict value \(\bot\)** (a **new error/ill-typed state**, not the source's empty star/empty constellation, not Girard's false proposition). Return \(\bot\) for any ownership overlap or newly formed cycle. For arbitrary generated x,y,z,

\[
(x\cdot y)\cdot z=x\cdot(y\cdot z)
\]

including all invalid triples, because the full raw union's **monotone invalidity** is detected in either order. The resulting algebra is a **total associative commutative monoid** with identity \((\varnothing,\varnothing)\), source-derived actual matching on all legal products and a new absorbing error.

**Caution:** This theorem covers the **generated state set** (interfaces admitting an internally valid forest source). It is not an assertion about arbitrary pairs (S,N) satisfying only a syntactic shape check. The cycle guard changes which future stellar contexts are permitted.

## 4. A genuine contextual quotient and the 2026 abstract hypotheses

For any two internally legal source forests with **I(Φ)=I(Ψ)**:

- exact equality of immutable S makes their **admissible context domains identical**, because legality of a combined context can be checked from the same S and the same visible boundary components;
- every compatible added forest context T produces **exactly the same residual component multiset** by Lemma 2.

Thus **I is a contextual congruence** under the explicit forest/ownership *typed context language*, not under *all* untyped stellar contexts.

It is nontrivial: the two distinct three-star path sources

\[
\Phi=[u,+a]+[-a,+b]+[-b,v],
\quad
\Psi=[+a]+[u,-a,+b]+[v,-b]
\]

both yield \(S=\{+a,-a,+b,-b\}\) and exactly **one residual [u,v]**. Their internal grouping differs; their typed interfaces agree, so all legal typed tests agree. **An explicit different raw source is quotient-identified; this is not merely raw syntax preservation.**

### Minimal 2026 measurement prerequisites only

On the **totalized algebra C** define \(p(\bot)=-1\) and \(p(x)=\text{number of indexed residual component stars in }x\) otherwise. It is a real-valued function on a total associative monoid. Hence

\[
M(x,y)=p(x\cdot y)-p(x)-p(y)
\]

satisfies the trefoil/2-cocycle identity by expansion and associativity. This supplies the **minimal input data** for Gastaldi–Jarvis–Seiller–Terilla, [_A Calculus of Types in Isbell Nuclei_](https://arxiv.org/abs/2606.03369) (2026), and Lucquin–Pellissier–Seiller, [_Linear Realisability and Implicative Algebras_](https://arxiv.org/abs/2602.06576) (2026).

**It does not prove** that the resulting weighted orthogonality corresponds to \(\perp_{\mathrm{fin}},\perp_1,\perp_R\), Girard-IV visible proofs, a meaningful nondegenerate linear logic, dependent mathematical judgments, or the extra identity/exchange/symmetry hypotheses of the implicative-algebra result. Many originally permitted source interactions are explicitly rejected by the new cycle-guard protocol.

## 5. Evidence: mathematical proof versus executable bounded model

Companion stdlib script: [two-port forest microcheck](../scripts/two_port_forest_interface_microcheck.py). It implements **exactly the forest-component execution formula**, **not a general unrestricted stellar evaluator**.

**Successfully executed locally:**
- Demonstrates the cycle-incidence construction for n=2..9 and provides the all-n argument above.
- Confirms the three-star two-edge P−Q−R interaction.
- Enumerates **61** internally valid raw forest sources (up to two templates from a 12-star vocabulary) and **58** distinct generated typed states including \(\bot\).
- Checks **195,112** total product-associativity and measurement-trefoil triples, including **170,488** cases with an invalid/conflict result.
- Checks raw-source embedding of **1,530** legal pairs and rejection of **2,191** illegal ownership/cycle pairs.
- Checks **6** admissible contexts for two distinct three-star sources with equal typed interfaces.

These are bounded finite checks and **do not replace** a Lean theorem or independently formalized graph-isomorphism quotient.

## 6. Source/architecture boundary and next falsification

**What advanced from Study 12:** We found both a *new failure* (unbounded cyclic diagram reuse at two ports despite ground terms, static ownership and ray injectivity) and a *positive repair* (a **forest-guarded, occurrence-aware boundary interface**) that supports two sequential interactions and an associative totalization.

**What remains unproved in the broader TS programme:**
- Allowing general **cyclic** source dependency graphs without sacrificing finite/useful execution; whether a more sophisticated trace or rational-graph representation is sufficient.
- Source-faithful treatment of arbitrary ray arity, **shared variables/MGUs**, subjective polarities, colour staging, infinite source constellations and repeated diagrams.
- Formal Lean proof of the **specific** forest-contraction/diagram-bijection lemma, including the **indexed output occurrence quotient** and closed-diagram filtering.
- Whether the ownership+forest guard is semantically defensible for the types and contexts mathematicians need, not merely a convenient algebraic typing discipline.
- Whether the 2026 weighted Isbell **middle** type construction yields useful nontrivial observable mathematical judgments for this very restricted algebra.

**Next gate (under existing #58):** test a source-calibrated **variable-bearing three-star path**. Unique signed ground port keys no longer capture unification-compatible potential partners; coherent global equation constraints and scoped substitutions may force richer interface structure. Formulate one concrete old/new contextual sufficiency statement or a counterexample before generalizing further. This is **not** a new roadmap or a Synthetic production architecture prescription.

**Status:** independent elementary proof and Python finite corroboration. **No Lean theorem**; no claim of completing ES2022 A/B0/B1/C/D and no new source erratum.
