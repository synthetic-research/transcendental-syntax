# Eng–Seiller 2022: stellar execution, operational proof dependencies and MLL completeness

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**20 October 2026 · Primary-source study following Girard I–IV and Eng–Seiller 2020**

**Source pinned:** Boris Eng and Thomas Seiller, [_Multiplicative linear logic from a resolution-based tile system_](https://arxiv.org/pdf/2207.08465), **arXiv:2207.08465v1, submitted 18 July 2022**, 66 PDF pages. The author's abstract and PDF were consulted, and the relevant original PDF text for §§2–7, numbered definitions, theorem statements, examples and selected proofs directly inspected. **Limitation of this reading:** the remote PDF service returned errors for requested screenshot renderings; typographical ambiguities requiring visual discrimination of mathematical notation (in particular Theorem 3.18's stray `Φ′`) are therefore listed as *check the typeset formula* rather than conclusively corrected. This is a **targeted deep theorem/dependency audit**, not a cover-to-cover independently verified proof, nor a new Lean formalization.

**Research governance:** [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) records primary-source coverage; [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) alone determines research priorities and A/B0/B1/C/D exit gates; [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) records established source discrepancies; [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) records actual Lean/source theorem provenance. Compare the [2020 primary audit](eng-seiller-2020-primary-source-audit.md) (PR #105 when drafted). Existing [source fusion audit](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/primary-fusion-source-audit.md), [2022 reconstruction](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/source-first-2022.md), and [confluence note](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/source-equation-order-confluence.md) already establish several source-level issues; do **not** claim rediscovery.

**Labels used below:** **S**: source statement directly read; **M**: independent elementary check, **not Lean**; **R**: a possible restricted/repair contract, **not the source definition**; **O**: open proof/correspondence question; **L**: Lean-checked in this repository, within the scope stated. We distinguish literal paper, author's apparent mathematical intent, and the repository's own repaired or restricted mathematics.

## 1. This is a new calculus, not merely the 2020 edition (§2)

| Feature | Eng–Seiller 2020 | Eng–Seiller 2022, precise source | Mathematical consequence |
|---|---|---|---|
| Rays | Prefix signed colour with ordinary term arguments | **Def. 2.2**: recursively coloured term grammar, **but PDF p. 9 explicitly says the development uses prefix-only coloured rays** | Full syntax grammar **does not imply** operational adequacy for arbitrary nested subjective colours |
| Stars | Nonempty finite family/multiset | **Def. 2.3**: finite **indexed** ray family, without explicitly requiring nonempty | Empty stars remain meaningful for output/cardinality; avoid silently importing 2020 nonemptiness |
| Constellation | Countable multi-collection of α-stars | **Def. 2.6**: countable **indexed** family of α-stars | Source-star occurrence identity matters; different indices may carry equal-valued stars |
| Diagrams | **Def. 18**: connected + **ray-injective at each occurrence vertex** | **Def. 2.16**: nonempty finite connected multigraph homomorphism; **simple ray-link graph**, *not* a degree bound on ray vertices | A two-edge fan sharing one ray is allowed by the literal 2022 test and disallowed by the 2020 ray-injectivity condition |
| Correctness | Joint solvability **and nonempty free rays** | **Def. 2.23**: joint solvability of the underlying problem (no nonempty-free-ray clause) | Correct *closed* diagrams can produce empty stars |
| Small-step | Informal/more limited fusion treatment | **Def. 2.22**: selected link solved, two endpoint ray positions consumed, new fused star created in **nondeleting** `Φ+φ` ambient constellation | The source does not describe residual routing when the chosen ray participates in an *additional* link |
| Big-step | Source MGU on all unpaired occurrence-local rays | **Defs. 2.21/2.23**: diagram-scoped underlying equations and actualisation; printed template-index and renaming formulas require care | One cannot assume a word-for-word equality between the 2020 and 2022 carriers |
| Execution | Correct saturated diagrams + finite-output pole | **Defs. 2.26–2.29**: all correct saturated diagrams, plus explicit **concealing** and **noise filtering** | These are distinct operations; later typing proofs depend on which is meant |

**S — source ray identities:** Definition 2.16 prints `IdRays(δ)={(δ(x),j) | x∈V(Gδ), j∈Iδ(x)}`, which uses source **template** indices `δ(x)` even though Figure 11 repeats template occurrences. Consequently, its printed set of ray identifiers can collide across vertices. The paper's intended ray-occurrence semantics should be reconstructed separately, as already noted in #30/source audits.

**S — source graph simplicity:** Def. 2.16 restricts the ray-link graph to be a **simple graph**. A simple graph allows degree two or more. It forbids loops on *ray vertices* and duplicate edges between the same pair of *ray vertices*; it **does not** require each ray port to participate in at most one edge. The issue cannot be fixed by merely assuming the diagram's source-star graph is simple (the condition concerns a different graph).

## 2. A concrete defect at the admissibility–saturation interface (§§2.16–2.23 and Figure 20)

### A two-edge fan admissible as *simple*, but not ray-injective

Define three distinct source-star templates, with local variables (renamed independently on diagram occurrences):

\[
P=[X,+c(X)],\quad
L=[-c(l(Y))],\quad
R=[-c(r(Z))].
\]

Take one occurrence of each. Let \(p\) be the \(+c(X)\) port, \(\ell\) the \(-c(l(Y))\) port, and \(r\) the \(-c(r(Z))\) port.

- Diagram \(\delta_L\) has one edge \(p\!-\!\ell\). It is connected and correct (the equation \(X=l(Y)\) has a solution). The other template \(R\) can be added as a new vertex.
- Diagram \(\delta_{L,R}\) has edges \(p\!-\!\ell\) **and** \(p\!-\!r\). Its *ray-link graph* is the ordinary simple path on vertices \(\ell,p,r\): **no loop, no duplicate edge**. The underlying *star-occurrence graph* is also a connected two-edge tree, and all three source templates are distinct. Thus the collision of repeated template indices is **not involved**.
- The induced global equations are \(X=l(Y)\) and \(X=r(Z)\). For distinct top constructors \(l\neq r\), no first-order substitution solves both. This diagram is therefore **incorrect** under Def. 2.23.

**M — decisive point:** Under Definition 2.19, saturation is maximality among **diagrams**, not maximality among **correct diagrams**. Since \(\delta_L \sqsubset \delta_{L,R}\) is a proper admissible graph extension, the **correct one-edge diagram** \(\delta_L\) is **not saturated**, even though its extension is incorrect. The symmetric argument applies to the one-edge \(p-r\) diagram.

This is an **independent finite incidence/unifiability check**: central ray degree two, ray-pair set cardinality two, and an impossible head-constructor equality \(l(Y)=r(Z)\). A standalone Python structural check confirmed the simple-vs-injective distinction; the symbolic impossibility is immediate by constructor disjointness. **No Lean theorem claimed.**

### What this means for the paper's Figure 20

**S:** Figure 20 (PDF p. 28) uses exactly \(\Phi=P+L,\ \Phi'=R\) as a counterexample to unrestricted **partial pre-execution**. It prints

\[
\operatorname{Ex}_{\{c\}}(\Phi)=[l\cdot X],\qquad
\operatorname{Ex}_{\{c\}}(\Phi+\Phi')=[l\cdot X]+[r\cdot X].
\]

The *intended* resource-linear interpretation—each ray used at most once—makes sense of those two separate resolutions. But **the literal Definition 2.16** admits the fan above, which is an **incorrect extension** of either candidate correct single-edge diagram, defeating their maximality under **Definition 2.19**.

**Narrow conclusion:** The *listed one-edge witnesses cannot justify the printed full-union normal form under the unrestricted literal diagram+saturation definitions without an extra admissibility, resource-linearity or corrected saturation condition*. We have **not** exhaustively computed every saturated diagram of arbitrary repetition size in the unrestricted calculus here, so we do **not** assert a replacement closed form for \(\operatorname{Ex}_{\{c\}}(\Phi+\Phi')\). Nor does this counterexample refute the *conceptual* noninterference problem; it challenges the example's compatibility with the paper's own operational contracts.

This diagnostic overlaps the existing general shared-ray fan obstruction in #30 and adds a **specific impact on the paper's own Figure 20 and the separation of correctness from saturation**. It should be tracked in #30 without inventing a second canonical roadmap.

## 3. Fusion–actualisation correspondence is a prerequisite (§§2.21–2.27)

### Statement as printed

- **Def. 2.21:** one underlying equation \(\operatorname{eq}(e)\) per selected link/edge \({e}\), but prints the *problem* as an extensional set \(P(\delta)=\{\operatorname{eq}(e):e\in E_\delta\}\).
- **Def. 2.22:** solve the chosen edge's equation, discard its two linked ports, substitute into surviving rays, merge source graph vertices and place a fused star in a **nondeleting** ambient \(\Phi+\phi\).
- **Def. 2.23:** correctness iff the global problem has a unifier; actualisation of a **correct** diagram uses a global principal solution with occurrence-local renamings and produces a residual star.
- **Lemma 2.24:** asserts diagram one-link fusion corresponds to *partial Martelli–Montanari execution*, using reordering/confluence of the **unification algorithm**.
- **Theorem 2.25:** claims contraction to actualisation in \(n=|P(\delta)|\) steps **for all diagrams**; the proof inducts on \(n\), saying zero equations means no links.

### Two separately checked boundary problems already in repo

**M — reused port:** the selected central ray in §2 above participates in a *second edge*. Def. 2.22 removes it upon first fusion without specifying a replacement ray for the remaining edge; the proposed result is no longer a source-typed labelled diagram if that edge is preserved. Prior independently checked repo fixtures establish this, including a **globally solvable fan**, so this is not merely the ill-formed equation family of the Figure 20 example.

**M — duplicate equations collapse under set cardinality:** take stars \(A=[+c(x),+c(x),u]\), \(B=[-c(y),-c(y),v]\), with **distinct ray positions** \(j=0,1\) in each, and two edges pairing \(j=0\) and \(j=1\) respectively. The ray-link graph is simple **and even ray-injective**. The two edge equations are extensionally identical after occurrence scoping. Thus

\[
|E_\delta|=2,\qquad |P(\delta)|=1
\]

under the literally printed **set** construction. Theorem 2.25's step count is therefore not well-supported by the induction's zero-link inference or its one-link-per-step premise. The repo already documented this in [primary-fusion-source-audit.md](https://github.com/synthetic-research/transcendental-syntax/blob/pre-reconstruction/docs/primary-fusion-source-audit.md); our finite check reconfirmed the issue.

**R — source-qualified theorem proposal (NOT established here):** work on **objective/prefix-only rays**, ray-injective diagrams, *edge-indexed* equation families, occurrence-local free ports, and chosen source MGUs. Then state the output-equivalence/port transport assumptions and prove one-step correspondence and induction. These are exactly #58 **A** restrictions; do **not** advertise the result as Theorem 2.25 for the literal unrestricted calculus.

**Further textual boundary:** Theorem 2.25 is worded "for all diagrams", while Def. 2.23 defined actualisation for **correct** ones; the theorem's well-typed domain must be clarified. This mismatch is independent of the set-cardinality problem.

## 4. Partial pre-execution, confluence and noninterference (§3.4)

**S — Figure 20's intended point:** if two contexts both need the same variable-bearing resource/port, executing part of the constellation early can remove one possible partner, so partial execution changes later behaviour. Regardless of the Figure 20 admissibility ambiguity above, the *intended distinction* is a real target for the paper's **shared-variable accessibility** relation (Def. 3.15).

**S — Def. 3.15:** \(\Phi\mathbin{\smallsmile_A}\Phi'\) (the paper's shared-variable relation) is defined through dependency-graph **path accessibility**, not merely syntactic equality of variable spellings. Two source stars can use the same printed symbol \(X\) but be scoped independently; accessibility must be computed relative to the combined graph.

**S — Lemma 3.17 (partial pre-execution):** with a stipulated no-shared-accessible-variable premise between \(\Phi\) and \(\Phi'\) for colours \(A\cup B\), the paper states a comparison of \(\operatorname{Ex}_{A\cup B}(\operatorname{Ex}_B(\Phi)\uplus\Phi')\) with direct joint execution. Its proof **blows up** an output star into the producing diagram and attempts a bijection on correct saturated producing diagrams. It relies on the earlier fusion–actualisation theorem to contract in the other direction.

**S — Theorem 3.18 (confluence):** for **disjoint colour sets** \(A,B\), its proof takes \(\Phi'=\varnothing\) in Lemma 3.17, then uses the fact that colours already executed are no longer available. The statement as PDF-text extracted includes a free \(\Phi'\) in the hypothesis \(\Phi\smallsmile_{A\cup B}\Phi'=\varnothing\), although it introduces only \(\Phi,A,B\). This looks like a **binder/editorial mismatch**: the proof evidently intends the vacuous \(\Phi'=\varnothing\) case. **Do not declare it a verified typeset erratum** until the rendered formula is independently inspected.

**L — Theorem 3.18 as printed fails under one reading of Def. 2.11** (`Calibration.ConfluenceCounterexample`, #175). Def. 2.11 calls two rays dual w.r.t. \(A\) "when both have at least one colour \(c\in A\)". The library reads this as: each ray has some colour in \(A\) (`Dual`). Then a ray coloured only in \(A\) and one coloured only in \(B\) can be \((A\cup B)\)-dual without being \(A\)-dual or \(B\)-dual. For \(\Phi=[f(+a(X),Y)]+[f(Z,+b(W))]\), \(A=\{a\}\) and \(B=\{b\}\):
- \(\operatorname{Ex}_B(\operatorname{Ex}_A(\Phi))\) and \(\operatorname{Ex}_A(\operatorname{Ex}_B(\Phi))\) are equivalent presentations of \(\Phi\);
- \(\operatorname{Ex}_{A\cup B}(\Phi)\) has the empty star, from the closed diagram linking the two stars, so it is not equivalent to either;
- the step of the proof that fails is \(\operatorname{Ex}_{A\cup B}(\operatorname{Ex}_B(\Phi))=\operatorname{Ex}_A(\operatorname{Ex}_B(\Phi))\);
- Lemma 3.17 with \(\Phi'=\varnothing\) holds on this example.

This is proved for every principal-unifier hypothesis, on the ray-injective domain with ES2022's correctness, and up to presentation equivalence, hence also for equality. Under the reading "both rays have the same colour \(c\in A\)", the example's two rays are not dual for any colours, and it does not bear on the theorem.

The two rays have internal colours. Def. 2.2 allows them, but the paper says right after it (p. 9) that it only uses prefix-coloured rays. So this example refutes Thm. 3.18 for the rays of Def. 2.2, which its "for any constellation" covers, and not within the prefix-only fragment.

**L — Within the prefix-only fragment** (`ConfluenceCounterexample.Prefix`, #178; `prefix_dual_union`, now in `PartialExecutionFragment`), a link joins \(c(\dots)\) and \(\mathrm{op}(c)(\dots)\).
- If \(A\) and \(B\) are closed under \(\mathrm{op}\), every \((A\cup B)\)-link between prefix rays is an \(A\)-link or a \(B\)-link, so this obstruction disappears. Whether Thm. 3.18 then holds is not formalised here.
- If they are not, as Def. 2.1's signed colours allow, the theorem fails within the fragment too. With \(\Phi=[+a(X)]+[-a(Y)]\), \(A=\{+a\}\) and \(B=\{-a\}\), two disjoint sets of colours, \(-a(Y)\) has no colour in \(A\) and \(+a(X)\) none in \(B\), but the two rays are \(\{\pm a\}\)-dual. The same failures follow, under the same scope.
- On prefix rays, `Dual`'s condition is thesis §49.10's, \(\mathrm{colours}(r)\cup\mathrm{colours}(r')\subseteq C\), since each ray has one colour. So this example also bears on the thesis's Thm. 64.10, which takes arbitrary disjoint sets of signed colours. For rays with internal colours the two conditions differ, and §49.10 itself is not formalised.

**L — Lemma 3.17 with \(\Phi'=\varnothing\), and Theorem 3.18, fail inside the head-coloured fragment** (`Calibration.PreExecutionCounterexample`, #180). Take \(\Phi=[+a(X),+b(X)]+[-b(0)]+[-a(Y),+c(Y)]+[-c(1)]\), with head-coloured rays and the name selections \(A=\{a\}\) and \(B=\{b,c\}\), both polarities included. On these rays the library's `Dual`, a common colour name and thesis §49.10 select the same links; read with one *signed* colour common to both rays, Def. 2.11 would select none, and the example would not apply.
- For \(A\cup B\), every ray has a partner, so a saturated diagram uses every ray and needs \(X=0\), \(X=Y\) and \(Y=1\): \(\operatorname{Ex}_{A\cup B}(\Phi)\) has no occurrence.
- For \(B\), the two stars with variables are committed separately, to \(X=0\) and \(Y=1\). Every ray of \(\operatorname{Ex}_B(\Phi)\) is \(+a(0)\) or \(-a(1)\), which do not unify, so \(\operatorname{Ex}_{A\cup B}(\operatorname{Ex}_B(\Phi))\) and \(\operatorname{Ex}_A(\operatorname{Ex}_B(\Phi))\) have occurrences.

The proof of Lemma 3.17, like the thesis's Lemma 64.9, expands each star of \(\operatorname{Ex}_B(\Phi)\) back into its producing diagram and asserts that the result is saturated; Thm. 3.18's proof applies Lemma 3.17. Here the \(a\)-link that executing for \(B\) erased is still in \(\Phi\), so the expanded diagram is not saturated. The condition on shared variables only concerns \(\Phi'\). This is proved for every principal-unifier hypothesis, on the ray-injective domain with ES2022's correctness, and up to presentation equivalence. Under the literal Def. 2.16 (a simple ray-link graph) the used \(b\)-ray could take a second \([-b(0)]\), so the failure is not proved for that domain.

**O — proof gap to audit:** Lemma 3.17's inverse uses the "confluence of fusion" obtained by appeal to Thm. 2.25. But confluence of **first-order unification steps** does not, without the admissibility and output-carrier arguments, produce a bijection on well-formed **source diagrams**. The paper's proof does not separately exhibit the full occurrence/multiplicity transport demanded by the literal relaxed admissibility. This is an issue of **unproved correspondence under the source as printed**, not a blanket assertion that all constrained confluence is false.

## 5. Externally specified MLL correctness, not circular "types" (§4)

- **S — Theorem 4.19:** execution of the particular *computation* translation of an **MLL+MIX proof-net** to its normal-form cut-free axiom constellation, via Lemma 4.18's local reduction cases. This is not a theorem about arbitrary stellar diagrams or all logical systems.
- **S — Theorem 4.26:** independently cited Danos–Regnier correctness: **MLL** requires every switching graph to be **connected and acyclic**; **MLL+MIX** drops connectedness and requires **acyclicity**.
- **S — Lemma 4.28 / Theorem 4.31:** a selected translation of correctness hypergraphs and tests identifies the external switching graph with a stellar dependency graph and states that a proof-structure is MLL-certifiable exactly when **each** switching test executes to the designated **one conclusion-star**. This is a finite **source-shaped format** of tests.
- **S — Corollary 4.32:** separates three observations for this **deterministic/exact proof-structure interpretation**: **finite outputs** ↔ acyclic switching, **exactly one output** ↔ connected+acyclic, **specified root-star** ↔ connected+acyclic. The equivalence is **not** asserted for every arbitrary constellation, where cardinality/multiplicity and extra producing witnesses may behave differently.

**O — external verification:** the corresponding independent Lean MLL source calculus and an actual cut-reduction/switching checker are part of #58 Track C. Counting the paper's theorems is not the same as verifying that our selected Lean source translation preserves **this** observation.

## 6. The three distinct poles and the finite/infinite semantics (§5)

**S — Definition 5.1** deliberately chooses three different *execution-based* orthogonality relations, not one "the" orthogonality:

\[
\begin{aligned}
\Phi\perp_{\rm fin}\Psi &:\iff |\operatorname{Ex}(\Phi\uplus\Psi)|<\infty,\\
\Phi\perp_{1}\Psi &:\iff |\operatorname{Ex}(\Phi\uplus\Psi)|=1,\\
\Phi\perp_{R}\Psi &:\iff \operatorname{Ex}(\Phi\uplus\Psi)=\{\operatorname{Roots}(\Phi\uplus\Psi)\}.
\end{aligned}
\]

All are **colour-parameterized** in the paper. In particular \(\perp_R\) fixes the *expected output star*, not merely the output cardinality.

**S — Lemma 5.2:** invariance of orthogonality under pre-execution depends on Lemma 3.17's **no-interference** hypothesis. It should not be used as an unconditional identity for every external test; if extending to arbitrary contexts, state explicitly which ones remain admissible or what refined interface makes the condition automatic.

**S — §5.1 (usine):** Defs. 5.3–5.9 attach **finite switching tests** as type labels for the **chosen MLL format**. These are effective *source-selected format tests*, not universal decidable truth for all constellations.

**S — §5.2 (usage):** Defs. 5.10–5.11 define pre-behaviours and behaviours characterized by (potentially **infinite**) sets of interaction tests; Prop. 5.13 characterizes them by **double orthogonality**. This abstract closure follows from orthogonality and does **not** on its own establish completeness for arbitrary dependent mathematical judgments. The paper's notion of behaviour does not add Girard IV's separate **visible-design** judgment by definition.

**S — Figure 32 / Theorems 5.20–5.21:** binary execution is **not associative in general**; the paper supplies its own counterexample. Its associativity and trefoil results require \(\Phi_1,\Phi_2,\Phi_3\) to satisfy the specified **shared-variable/path-accessibility** noninterference condition, not merely distinct source names. These results **cannot** be exported as unconditional laws of context composition. If implementing a category of behaviours, restrictions on re-addressing and composition still require proof; §7 explicitly lists a full categorical model as prospective work.

## 7. What the 2022 completeness result actually adds (§6)

### 7.1. Source predicates matter

**S — Def. 6.9:** a constellation is **proof-like** relative to a **specified MLL sequent** \(\vdash\Gamma\) only if it consists of **binary stars** and its indexed rays are **exactly** the atomic occurrence addresses \(\#\Gamma\). Proof-like does **not** imply its atom linking is correct; Example 6.10 explicitly gives a **wrong linking** with the correct shape.

**S — Theorem 6.11 (MLL+MIX):** if a constellation belongs to the usual interpretation of \(\vdash\Gamma\) **and** is proof-like, it is the axiom-link translation of an **MLL+MIX proof-net**. The proof uses source switching tests to reject incorrect linkings (Lemma 6.8 / Cor. 4.32). This is not a completeness theorem for arbitrary untyped constellations.

**S — Theorem 6.12 (MLL):** source-specific **soundness** for the paper's normal form of MLL proof-nets, under either single-output or root-star orthogonality.

**S — Definition 6.13** introduces **strict interpretations**

\[
\langle\!\langle\vdash\Gamma\rangle\!\rangle_\Omega^1
=\operatorname{Tests}(\vdash\Gamma)^{\perp_1},\quad
\langle\!\langle\vdash\Gamma\rangle\!\rangle_\Omega^R
=\operatorname{Tests}(\vdash\Gamma)^{\perp_R}.
\]

They are defined directly by orthogonality against **all prescribed tests**, not simply equated to the earlier usual behaviour interpretation without proof.

**S — Theorem 6.14 (the advance over 2020):** if \(\vdash\Gamma\) is a **provable MLL sequent** and a **proof-like** \(\Phi\) belongs to one of the **strict interpretations** above, then \(\Phi\) is the axiom constellation of an **MLL proof-net**.

This **is** an ordinary-MLL completeness theorem missing from the 2020 paper, but only **under the strict-interpretation, provable-sequent and proof-like hypotheses**. Calling it unrestricted completeness for all stellar computation would change the statement. The proof reconstructs a putative linking and checks the Danos–Regnier condition using Cor. 4.32. It does not derive arbitrary theorem statement formation, nonmultiplicative logics, contexts/reindexing/comprehension or mathematical intended meaning.

**S — §6.3 (adequacy):** the authors relate finite *usine* tests to *usage* via soundness and the **independent fact** of proof-net cut-elimination. In this particular translation, the intended adequate future interactions are therefore **already justified through a known MLL proof theory**. This is a strong reconstruction of the MLL fragment, not a proof of source-independent unrestricted mathematical adequacy.

## 8. Cross-edition separation and research interfaces

| Gate | What the source warrants | Unproved correspondence |
|---|---|---|
| A (operational) | Selected-prefix intended fusion/unification and actualisation, with source problems above | A source-qualified port/value correspondence and induction under explicit edge/witness identities (#58 A) |
| B0 (pre-execution) | Shared-accessibility no-interference condition, Lemma 3.17, Thm. 3.18 sketch | Source-level witness bijection and failure fixture respecting the chosen saturation semantics (#58 B0) |
| B1 (observation) | Separate \(\perp_{\rm fin},\perp_1,\perp_R\) and explicit nonassociativity | Explicit **output occurrence / multiplicity** semantics and contextual congruence, with named permitted tests (#58 B1; #62/#64) |
| C (MLL calibration) | Independently specified MLL proof structures, cut reduction, Danos–Regnier tests, strictly qualified **Thm. 6.14** | Actual Lean simulation & external switching oracle; proof-like/strict interpretation translation (Track C) |
| D (foundation) | One interaction-based characterization of a **fixed** fragment of logic | Formation and coherent substitution of general mathematical judgments; preservation of intended mathematical meaning (#58 D) |

**Important source-edition comparison:** Girard I's original tree and correct-diagram requirements, Eng–Seiller 2020's ray-injective graphs and output-finiteness, Eng–Seiller 2022's simple-ray-link graphs, and the thesis's template-replacing diagram contraction are **four distinct contracts**. No single automatic equivalence theorem connects them.

## 9. The first testable next statements

The following are **our proposed experiments**, not claims in the 2022 paper:

1. **F1 — Figure 20 under literal simple links:** encode three *distinct source templates* \(P,L,R\), two links, a strict extension \(\delta_L\sqsubset\delta_{L,R}\), simple ray-link admissibility, and global non-unifiability. Then prove or refute that Figure 20's *claimed one-edge saturated witness* exists in the unrestricted calculus. Keep the all-diagrams vs correct-diagrams saturation distinction explicit.
2. **F2 — Theorem 2.25 in two contracts:** formalize the exact literal relaxed-graph conclusion versus the repaired **ray-injective, edge-indexed, objective** theorem; give a refuting fixture for the former or a theorem for the latter. Never conflate the contracts.
3. **F3 — A concrete strict MLL example:** from a *separately specified* proof-structure, build two candidate binary axiom-link constellations with exactly the same atom address inventory, one Danos–Regnier correct and one wrong. Verify the source's \(\perp_1,\perp_R\) testing interpretations distinguish them independently of any stellar definition of “correct”.
4. **F4 — Observable invariance under contexts:** fix an external testing language and output-occurrence equivalence in advance, then test whether any proposed summary \(I(\Phi)\) preserves the three distinct poles under the allowed **noninterfering** contexts. The expected result may be a counterexample.
5. **F5 — Source-version bridge:** after fixing explicit semantics for witnesses/multiplicity, test a translation from **2020 ray-injective diagrams to 2022** and prove exactly which directed preservation properties follow. Do **not** assume equivalence back from 2022.

**Verdict:** This 2022 work is a serious advance in **ordinary-MLL strict completeness**, and a precise primary source for several new operational and observational notions. But *as printed* its relaxed diagram condition, saturation definition, duplicate-equation set cardinality and source-scoping formulas need explicit mathematical treatment before Theorems 2.25 and 3.17 can be imported as unrestricted axioms. Its MLL adequacy is restricted to a selected translation and already validated proof theory; it is not yet the general computational foundation for Synthetic.

**Source link and page map:** https://arxiv.org/pdf/2207.08465 — §2.2 (PDF pp. 8–9), §§2.11–2.23 (pp. 11–15), Thm. 2.25 (p. 16), Figure 20 & Lemma 3.17 (pp. 27–29), Thm. 3.18 (p. 29), Thm. 4.19 (p. 37), Thm. 4.31 / Cor. 4.32 (p. 43), Def. 5.1 (p. 44), Defs. 5.10–5.13 (pp. 48–49), Figure 32 / Thms. 5.20–5.21 (p. 50), Def. 6.9 / Thm. 6.11 (p. 56), Def. 6.13 / Thm. 6.14 / §6.3 (pp. 57–58). These are approximate 1-based PDF pages, not independently reconciled print-versus-PDF pagination for all sections.
