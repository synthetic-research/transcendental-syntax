# Cross-source execution and observational separation

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**20 October 2026 — primary-source comparative study, tracking #99**

**Scientific result:** The four execution contracts cannot be silently identified. Two minimal counterexamples separate (a) strong-normalization and diagram correctness across editions, and (b) the 2022 finite/one/root observational poles. They do not assume or repair any disputed fusion theorem. This study adds independently checked mathematics and does **not** certify all published proofs or a new Lean theorem.

**Research governance:** #99 tracks primary-source reading; #58 alone prioritizes A/B0/B1/C/D theorem gates; #30 owns source discrepancies; #17 owns Lean/source provenance. Relevant earlier audits: PRs #100–#103 (Girard I–IV), #105 (Eng–Seiller 2020), #106 (Eng–Seiller 2022), #108 (Eng thesis).

## 1. Four incompatible-looking execution contracts

| Primary text | Diagrams | Correctness | Normalisation / interpretation |
| --- | --- | --- | --- |
| Girard I, 2016, §2.3, PDF p. 8 | Connected **trees**, uniform-variable and globally non-matchable source rays | Joint unification of selected underlying edges; *closed correct diagrams are possible* | Strong normalization = **finitely many correct diagrams AND no correct closed diagrams**. |
| Eng–Seiller 2020, Defs. 18, 25, 27, 29, PDF pp. 5–7 | Connected **ray-injective** graphs (tree subcalculus optional) | Joint unifier **AND at least one free ray** | Evaluate correct saturated diagrams; strong normalization = **finite output constellation**, not Girard's two clauses. |
| Eng–Seiller 2022, Defs. 2.16, 2.19, 2.23, 2.27–2.29, PDF pp. 12–17 | Connected graphs with **simple ray-link graph**; not explicitly per-ray injective | Joint unifier, **without the nonempty-free-ray condition** | Evaluate correct saturated diagrams; **empty star [] is allowed** and may be removed separately by **noise filter**. |
| Eng thesis, 2023 with March 2026 prose-only revised HAL v2, §§49.16, 49.21, 49.33–49.42, 52.3 | Per-vertex **injective** ray incidence, but loop-half-edge and template-identity subtleties remain | Joint unifier (closed diagrams allowed) | Abstract indexed outputs retain producing diagram multiplicity; printed ambient-degree free-ray and template-deleting contraction contracts remain problematic (#30). |

Girard II introduces substitution-indexed coherent dendrites and mosaic witness identities; Girard III adds moulds and the still-open epidictic project; Girard IV distinguishes **behaviour membership** from **visible proofs**. These are additional tests/structures, not an automatic common notion of normalization.

**Sources:** [Girard I PDF](https://girard.perso.math.cnrs.fr/trsy1.pdf), §§2.2–2.4; [Eng–Seiller 2020 v1](https://arxiv.org/pdf/2007.16077v1), Defs. 18–30; [Eng–Seiller 2022 v1](https://arxiv.org/pdf/2207.08465v1), Defs. 2.16–2.29 and 5.1; [Eng thesis HAL v2](https://hal.science/tel-04179276v2), §§49–52.

## 2. Cross-source separating witness: one closed two-star diagram

Fix a selected colour a and the two-source-template constellation

    Sigma = [+a(X)] + [-a(Y)].

The variable names are *star-local*; the selected edge connects two separate occurrences. Each one-ray star meets Girard I's same-variables condition, and the two literal opposite-coloured rays are non-matchable as ordinary coloured terms. The underlying edge equation is **a(X)=a(Y)**, with MGU **X:=Y**.

There is a two-vertex, one-edge **tree** connecting the complementary rays. Each vertex uses its single port exactly once. The edge problem is solvable and the diagram has **no free rays**.

1. **Girard I:** This diagram is correct but closed. Hence **Girard-I strong normalization is false** by §2.3's second necessary clause. No cut-elimination or logical soundness conclusion follows.
2. **Eng–Seiller 2020:** Definition 25 **declares this same diagram incorrect**, despite its solvable equation, because the free-ray set is empty. All **one-vertex** diagrams are strictly extendible by the complementary template. A **connected diagram of three or more vertices is impossible** under Definition 18's ray injectivity: every vertex has at most one incident selected edge, and a connected graph of at least three vertices has a vertex of degree at least two. Thus **no correct saturated diagram exists**, so **Ex(Sigma) is the empty constellation**. Definition 29 consequently says Sigma **is strongly normalizing** because the output is finite.
3. **Eng–Seiller 2022:** Definition 2.23, by contrast, calls the same closed diagram **correct** and its actualised residual is the **empty star**. **Do not infer the whole Ex(Sigma)** without resolving the paper's relaxed simple-link saturation/occurrence-indexing contract: different admissible extensions can matter.
4. **Thesis:** §49.34 similarly counts closed solvable diagrams as correct; its global free-ray formula and contraction type remain separate issues, already in #30.

**Independent conclusion (proved by the degree and MGU arguments, not Lean):** Girard-I and ES2020 **strong-normalization predicates disagree** on a common simple source constellation. ES2020 and ES2022 **diagram-correctness predicates disagree** on a common source graph. A source-to-source translation preserving those exact predicates cannot simply identify the corresponding objects *and* return the same judgments. This is a **domain/predicate distinction**, not a refutation of the theorems in either paper.

## 3. The 2022 three poles are strictly distinct on zero-link constellations

Eng–Seiller 2022 **Definition 5.1** offers three different orthogonality relations, corresponding for a tested constellation Phi against the **empty test constellation** to:

    Pfin(Phi): number of Ex(Phi) output stars is finite
    P1(Phi):   number of Ex(Phi) output stars is exactly one
    PR(Phi):   Ex(Phi) is exactly one star Roots(Phi)
               where Roots(Phi) consists of all UNCOLOURED input rays.

**Zero-interaction lemma:** If the selected-colour dependency graph has **no links**, the only connected source diagrams are **zero-edge, single-vertex diagrams**. Each is correct, saturated, and actualises to its unmodified source star. Thus **Ex(Phi)=Phi** for such constellations, up to star-index conventions. The lemma uses no hypothetical fusion repair.

The following five cases all have no possible links:

| Input Phi | Ex(Phi) | Pfin | P1 | PR |
| --- | --- | --- | --- | --- |
| Empty constellation (zero stars) | Empty constellation | true | false | false |
| One **empty star** [] | One **empty star** [] | true | true | true |
| One **uncoloured** star [u] | [u] | true | true | true |
| One **unmatched coloured** star [+a(z)] | [+a(z)] | true | true | false |
| Two **distinct uncoloured** stars [u]+[v] | [u]+[v] | true | false | false |

In the coloured case, Roots(Phi) is **the empty star**, not [+a(z)]. In the two-star case, Roots(Phi) is the one star [u,v], not two separate stars. Use **distinct** u and v to avoid presupposing a multiplicity quotient for equal values.

**Elementary mathematical theorem:** PR implies P1 implies Pfin, and **both converses fail even in the zero-link source fragment**, where saturation, unification and confluence are trivial. A single generic boolean result cannot faithfully stand for all three.

## 4. Empty star and empty constellation: noise filter changes two observations

2022 Defs. 2.3 and 2.6 explicitly distinguish the **empty star** [] from the **empty constellation** with no stars. Definition 2.29's *noise filter* removes empty stars. For input Phi consisting of **one empty star**:

    Ex(Phi) = one empty star          => (Pfin, P1, PR) = (true, true, true)
    noiseFilter(Ex(Phi)) = no stars   => (Pfin, P1, PR) = (true, false, false)

Here **PR retains the expected root star of the original input** as its observation. This is an independent exact **counterexample to treating noise filtering as automatically preserving every 2022 orthogonality pole**, not a claim that the paper asserts such preservation.

These examples also explain why "no output" cannot automatically be equated to "one empty proof" or "no successful interaction".

## 5. Cross-edition theorem transfer: obligations, not analogies

- **Girard I §2.4:** staged colours with **original strong normalization**; do not import it as the full graph/finite-output execution law.
- **ES2020 Theorem 30:** disjoint colour sets, ray-injective diagrams and tree/full variants; a proof **sketch**. The theorem is false in ES2020's own setting, in both variants (#30, finding 4; checked by hand, not formalised): for `[+a(x), +b(x)] + [−b(0)] + [−a(y), +c(y)] + [−c(1)]`, with A = {a} and B = {b, c}, `Ex_{A∪B}` is empty but `Ex_A(Ex_B)` is `[+a(0)] + [−a(1)]`. The same constellation refutes ES2022 Thm 3.18 in Lean (#180). See the [ES2020 audit](eng-seiller-2020-primary-source-audit.md) and PR #105.
- **ES2022 Thm. 2.25 → Lem. 3.17 → Thm. 3.18:** literal **simple-ray-link**, nondeleting Phi+fused-star and printed set of edge equations; pre-execution requires **noninterference**. Source-index/port identity, duplicate equations and the shared-ray fan still need a stated restricted calculus and proof before unconditional use.
- **Thesis §49.38 → §§64.9–64.10:** **template replacement** and ray injectivity; printed ambient free-ray formula and repeated-template deletion obstruct literal unqualified contraction. §64.10 is in the **objective execution** chapter, despite broad theorem wording; §87.2 calls general subjective semantics unresolved.
- **ES2022 Theorem 6.14 / thesis §70.26:** **ordinary MLL** is fully complete in their **provable-sequent + proof-like exact-address + strict tests-based interpretation** fragment. This is a significant logical reconstruction, not a proof of full dependent mathematical syntax or intended mathematical truth.

**No general source equivalence is asserted.** The first future constructive statement should be a **directed theorem** preserving an explicitly chosen observation and a small source diagram family, not a source-agnostic execution API or unnamed equivalence.

## 6. Reproducibility and research boundary

Companion **[scripts/cross_source_contract_microcheck.py](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/scripts/cross_source_contract_microcheck.py)** checks the five zero-link cases, the strictness of the poles, the empty-star filter, the two complementary ports and the small closed-graph argument. It is a **bounded diagnostic**, not a general diagram enumerator, unifier or Lean theorem.

For #58's future *contextual adequacy* gate, fix a source-indexed interface I, a **specific set of allowed contexts T**, and an observation O among the distinct published poles, then test:

    I(Phi)=I(Psi)  =>  for all allowed T, O(Phi + T)=O(Psi + T).

**Next primary-source work:** the 2026 papers **Linear Realisability and Implicative Algebras** and **A Calculus of Types in Isbell Nuclei**, to check whether the **associative execution product and quantitative measurement** assumed there can actually be constructed from a specified stellar calculus. Abstract algebraic existence must not be misrepresented as a proof repairing the concrete calculus.

**Confidence status:** Primary definitions read; elementary bounded examples independently checked; full published proof reconstruction and Lean translation outstanding. This does not change the research-priority order in #58.
