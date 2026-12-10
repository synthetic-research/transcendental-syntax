# Eng–Seiller (2020): stellar resolution, proof-net correctness and execution semantics

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**20 October 2026 · Primary-source audit**

**Source pinned:** Boris Eng and Thomas Seiller, *Stellar Resolution: Multiplicatives*, **arXiv:2007.16077v1**, dated 31 July / 3 August 2020, [authoritative arXiv PDF](https://arxiv.org/pdf/2007.16077) (24 PDF pages). Directly reviewed the paper's §§1–5, with focused scrutiny on Definitions 1–29, Theorems 30, 48, 55, 68–70 and 73–75, together with the stated proof sketches and examples. The source explicitly calls some proofs **sketches**; this audit does not promote them to independently verified theorems or assert a Lean reproduction.

**Governance:** [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) tracks primary reading; [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) is the **single research-priority/theorem-or-counterexample exit-gate authority**; [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) tracks independently confirmed source discrepancies/errata; [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) tracks verified Lean theorem provenance. Girard I–IV audits are in PRs #100–#103 (potentially still pending merge when this note was written).

**Evidence categories:**
- **S — Source:** an explicit definition, proof statement, example or author caveat in this paper.
- **M — Independently checked mathematics:** elementary counterexample or small symbolic diagram checked independently, *not Lean*.
- **H — Hypothesis/repair:** a proposed reading, restriction, or formalization target; **not** certified by the paper.

## 1. What is actually formalized (§1–2.2, PDF pp. 1–4)

The introduction situates stellar resolution in Girard's transcendental syntax and Geometry of Interaction, explicitly describing it as a **first step** toward a rigorous first-order programme, not as a complete realization of all of Girard III/IV or general mathematical meaning.

**S — Grammar:** Definition 8 uses *prefix* polarized rays `±c(t₁,…,tₙ)` or plain terms `t`, where the arguments `tᵢ` are ordinary first-order terms. The signature includes unpolarized colour function symbols, but the grammar does **not** include arbitrarily signed symbols nested inside term arguments. This is not equivalent by definition to Eng's thesis's fully recursive signed-term syntax (§48). The 2022 formalism permits a more general ray grammar, even though that paper explicitly studies an objective/prefix fragment for its main execution results.

**S — Carrier:** Definition 10: stars are **nonempty finite multisets of rays**; there is **no Girard-I constraint** that all rays of a star have exactly the same variable set or must be mutually non-matchable. Definition 13: constellations are **countable (possibly infinite) multisets of α-equivalence classes of stars**, with star-local variable scopes. The multiset/occurrence indexing is indispensable when distinct producing diagrams yield equal-looking results; do not silently turn it into an extensional set of ray values.

**S — Graphs:** Definitions 15–16 form a colour-specific *unification multigraph* using complementary-polarity, first-order-matchable rays; a source graph can have loops. Definition 18 then constructs **finite connected** diagrams with a graph homomorphism to this unification graph, with **injectivity of the incident edge-to-ray assignment at each occurrence vertex**. Tree-like diagrams are a separately named subfamily. Notation 19 indexes paired/free rays by **diagram occurrence vertex** and **ray position**. This is substantially more precise than Girard I's restricted tree construction and stronger than the literal ES2022 Definition 2.16 simple-link condition.

**S — Two independent checks for diagram correctness:** Definition 25 requires (i) at least one unpaired free ray and (ii) *joint* solvability of all selected underlying edge equations (Definition 22), after occurrence-scoped renaming. Pairwise edge duality alone **does not imply** that one substitution solves their conjunction. Actualisation substitutes a selected MGU into all unpaired rays.

**S — Saturation:** Definition 23 uses maximality under occurrence-labelled diagram extension, not merely “all graph vertices in the finite constellation have been visited.” The source allows **new occurrences of a template star**, even after the finite set of templates was exhausted. This subtlety matters for interpreting infinite execution and counterexamples.

**S — Strong normalisation:** Definition 29 requires that execution `Ex_A(Σ)` be a **finite constellation**. Girard I additionally required finiteness of correct diagrams and absence of correct closed diagrams. Execution here is defined through **saturated correct** diagrams, and a candidate that is closed or otherwise incorrect contributes no residual star. The two authors' normalization predicates **must not be conflated**. Likewise, `Ex_A` exists syntactically for constellations whose result may be infinite; Girard's staged operations could be undefined under his stronger admissibility/normalization precondition (as Remark 31 explains).

**Unsettled source-level issue:** Definition 27 displays actualisation output via **set-builder and union notation** while the surrounding mathematical carriers are **multisets**. It is not enough to decree an arbitrary multiplicity quotient. Compare ES2020 Defs. 10/13/25/27 and Eng's later thesis §52.3 (distinct diagrams can yield repeated equal-valued stars). A future formalization must fix the *producing-diagram witness index* and quotient explicitly. This is already tracked by #62 and #58 B1.0.

## 2. The 2020 Church–Rosser theorem: statement versus proof (§2.4, pp. 6–7)

**S — Theorem 30** is stated for **disjoint active colour sets** \(A\cap B=\varnothing\), separately for full graph execution and its **tree-like** version:

\[
\operatorname{Ex}^{*}_B(\operatorname{Ex}^{*}_A(\Sigma))
\cong \operatorname{Ex}^{*}_{A\cup B}(\Sigma)
\cong \operatorname{Ex}^{*}_A(\operatorname{Ex}^{*}_B(\Sigma)),
\quad *\in\{\text{full},\text{tree}\}.
\]

The text prints equality and calls the proof a **sketch**. Our \(\cong\) emphasizes the necessary star/diagram occurrence and α-renaming equivalences; this notation is an **audit question**, not an amendment established by the paper. The theorem is **not** about arbitrary rewriting strategies, coloured substitutions at arbitrary nesting depth, interacting *non-disjoint* colour families, or all later stellar calculi.

**S — Forward proof idea:** “Blow up” each vertex of a B-coloured diagram of \(\operatorname{Ex}_A(\Sigma)\) into the A-coloured source diagram that produced that star. Occurrence-identified free rays determine where B-links attach.

**M — A precise problem in the printed *inverse construction*** (PDF p. 7, immediately before Remark 31):

The proof says that, in order to invert the blow-up of **A-diagram components into B-diagrams**, one should **remove the A-coloured edges** and then **contract the resulting connected components**. That procedure does not reconstruct the A-components: on the three-vertex path

\[
v_0\xleftrightarrow{\;A\;}v_1
   \xleftrightarrow{\;B\;}v_2,
\]

removing A leaves components \(\{v_0\}\) and \(\{v_1,v_2\}\), and contracting them preserves an **A**-edge. The intended decomposition after first executing **A** instead has components \(\{v_0,v_1\}\) and \(\{v_2\}\), obtained by **removing the B-edges**, then contracting the A-components and preserving the B-edge.

**Status:** **confirmed mismatch in the printed proof sketch**, with an elementary graph counterexample to *that inverse recipe*. The proposed correction “remove B, not A” is **H**, and no correction of the proof can rescue the statement: **Theorem 30 is false in ES2020's own setting** (#30, finding 4; checked by hand, not formalised). Take `Σ = [+a(x), +b(x)] + [−b(0)] + [−a(y), +c(y)] + [−c(1)]`, with A = {a} and B = {b, c}. For A ∪ B, the only saturated diagram is the path through all four stars; it is closed and its equations `x = 0`, `x = y`, `y = 1` have no solution, so `Ex_{A∪B}(Σ) = ∅`. For B, the saturated diagrams are the two single links `+b(x)`–`−b(0)` and `+c(y)`–`−c(1)`, each solvable with a free ray, so `Ex_B(Σ) = [+a(0)] + [−a(1)]`; these two stars do not match, so `Ex_A(Ex_B(Σ)) = [+a(0)] + [−a(1)] ≠ ∅`. Every diagram here is a tree, so the tree-like version fails too. The same constellation refutes ES2022 Thm 3.18 in Lean (#180). Put the textual mismatch in #30; do not silently rewrite the source.

### Positive finite calibration: a two-colour path

This is **our independent example**, not a published ES2020 example. Use occurrence-local variables \(x,y,z\) and three stars:

\[
\begin{aligned}
S_0 &= [+a(f(x)),\,u(x)],\\
S_1 &= [-a(y),\,+b(g(y)),\,v(y)],\\
S_2 &= [-b(z),\,w(z)].
\end{aligned}
\]

Link \(S_0{+a}\) to \(S_1{-a}\) and \(S_1{+b}\) to \(S_2{-b}\). All coloured ports are used, and uncoloured \(u,v,w\) rays remain free.

- **A then B:** \(y=f(x)\), then \(z=g(f(x))\).
- **B then A:** \(z=g(y)\), then \(y=f(x)\), hence \(z=g(f(x))\).
- **Simultaneously:** unify \(a(f(x))=a(y)\) and \(b(g(y))=b(z)\).

All three yield the same free-ray star (up to scope-renaming):

\[
[\,u(x),\ v(f(x)),\ w(g(f(x)))\,].
\]

**Verification:** independently checked by a standalone Python symbolic-substitution diagnostic and by direct equations. The three-vertex diagram is connected, ray-injective, globally unifiable, has free rays, and is saturated against *further additions* of these template stars because all polarized ports participating in the source are occupied. This checks **one diagram/example**, not a bijection between *all* producing diagrams or full Theorem 30.

**S — Remark 31:** the authors explain Girard I's staged-order counterexample by pointing out that Girard required normalization where their \(\operatorname{Ex}^{*}\) is still defined (possibly as empty). This is a **change of semantics and definedness**, not a proof that Girard's stronger operational predicate was mistaken.

## 3. A source contradiction in saturation examples (§2.3–2.4, pp. 5–6)

**S — Example 14 / 24:** \(\Sigma_a=[-a(x),+a(x),-b(x)]\). Example 24 says no saturated diagram exists, because another copy can always be connected; Example 28 goes on to say only \(\Sigma_{\mathrm{ex}}\) from Example 14 has saturated diagrams.

**M — Direct counterexample in the authors' unrestricted graph model (already documented in #30):**

Take \(n\ge3\) distinct occurrence vertices of the same star. At each \(i\in\mathbb Z/n\mathbb Z\), link its \(+a(x_i)\) port to the \(-a(x_{i+1})\) port of the next occurrence. The resulting **cycle** is:

1. finite and connected, with valid homomorphism to the source unification graph's a-loop;
2. **ray-injective** at each vertex, because \(-a\) and \(+a\) use distinct ray positions exactly once;
3. **correct**, because the equations \(x_0=x_1=\dots=x_{n-1}\) are jointly unifiable, and \(n\) \(-b\)-ports remain free;
4. **saturated**, because no \(a\)-port remains unused and the template provides **no \(+b\)** counterpart to the free \(-b\) rays.

In particular **\(n=3\)** is a simple graph cycle, so the counterexample does not rely on self-loop incidence conventions or parallel edges. The \(n=3,\ldots,7\) cases were explicitly checked by a standalone finite incidence/equation diagnostic, with no violations.

The resulting outputs for different \(n\) have different numbers of free \(-b\) rays; the full normal form can therefore be **infinite**, consistent with the source's intended conclusion that \(\Sigma_a\) is **not strongly normalizing**. **The printed statements that no saturated diagrams exist are false for the unrestricted source definition**, but this does not prove the model's overall normalization conclusion false. In the **tree-only** fragment the same ring is not a permissible diagram.

**Provenance:** This is a recheck of #30's existing diagnosis, **not a newly discovered source bug**, and no Lean proof is claimed.

## 4. "Partial order" of rays is only a preorder as printed (§4.3, p. 16)

**S — Definition 60** sets \(r\preceq r'\) when \(r'= \theta(r)\) for some substitution \(\theta\), and calls the relation a **partial order** on the set of rays.

**M — Antisymmetry fails on raw rays**. For distinct variables \(x\ne y\), take \(r=+f(x)\), \(s=+f(y)\) with \(f\) a unary colour:

\[
r\preceq s\quad [x\mapsto y],\qquad
s\preceq r\quad [y\mapsto x],
\qquad r\ne s
\]

as literal ray expressions. Therefore the instance relation on **raw rays** is a **preorder**, not a partial order. Quotienting by renamings could repair antisymmetry in the first-order term setting, subject to a precise definition of the quotient, but **Definition 60 does not state that quotient on rays**, whereas Notation 12 explicitly quotients *stars*.

**Consequence:** Definitions 59/61's `prefix` and location calculations, then Theorems 68–70, must say whether they mean a preorder of raw rays, equivalence classes modulo renaming, and “minimal” relative to a **strict** order. The PDF-to-text rendering of Definition 59's quantifier also looks suspiciously reflexive; **do not declare a second erratum without typeset confirmation**. The antisymmetry counterexample above does **not** depend on that ambiguity.

**Status:** an elementary checked source-statement qualification; report it to #30. It does not negate biorthogonal closure in Proposition 63, which follows from an abstract orthogonality Galois connection and does not require this ray-order claim.

## 5. The MLL adequacy chain is more restricted than the introduction (§§3–4, pp. 11–19)

This paper has *several distinct claims* requiring separate calibrations.

| Source | Exact role and restrictions | What this audit has independently checked |
|---|---|---|
| **Lemma 47 / Theorem 48** (PDF p. 13) | Executing the **specific stellar translation** of a proof-net simulates MLL cut-elimination and yields the translated cut-free normal form; proof is by induction using the local translation and cut steps. | The theorem statement and dependency; **not** a Lean theorem or reconstruction of the entire translation. |
| **Theorem 55** (PDF p. 15) | A translated MLL proof structure is a correct proof-net iff **every prescribed switching ordeal** executes to the **designated conclusion star**. The source explicitly labels the proof a **sketch**; connectedness and acyclicity both matter. | Examined the statement, sketch and positive/negative Figure/Example 57. **No independent proof-net checker** claimed. |
| **Corollary 56** (PDF pp. 15–16) | Strong normalization of the ordeal interactions characterizes **acyclicity of switchings**, not connectedness; this is the distinction enabling MLL**+MIX**. | Checked the logical distinction in the source, not its correctness proof. |
| **Definition 58 / Prop. 63** (PDF pp. 16–17) | Orthogonality means **finite execution** of the combined constellations. Conducts are biorthogonal closures of suitable constellation families. | Direct source reading; the closure is a general Galois property, not full abstraction for arbitrary mathematical interfaces. |
| **Theorems 68–70** (PDF p. 17) | Location-restricted execution associativity, trefoil and an alternative linear implication characterization. The source's displayed hypothesis and prose must be reconciled before removing restrictions. | Proof texts inspected. Theorem 68 reasons that **disjoint locations have no interactions**; this does **not** prove unrestricted interaction associativity. |
| **Theorem 73** (PDF p. 19) | **Full soundness** for translated MLL+MIX proof-nets, relative to a basis of interpretations, and with the result **proof-like** at a specified set of atom addresses. | Source dependency inspected; not an independent proof. |
| **Lemma 74 / Theorem 75** (PDF p. 19) | **Full completeness only for proof-like constellations** (Definition 72: binary stars and exactly the prescribed locations) in the selected MLL+MIX interpretation. Lemma 74 uses switching ordeals and an induction; the converse invokes Corollary 56. | The precise proof-like restriction and dependence on the correctness criterion are confirmed. No general completeness for unrestricted constellations follows. |

**S — Explicit limitation:** At the beginning of §4.4, the authors state that they are **still working on** the corresponding MLL-without-MIX completeness result. Section 5 likewise lists additives and exponentials as **future work**. Therefore **full completeness for MLL+MIX does not imply full completeness for ordinary MLL**, and certainly not dependent type theory, first-order quantification, or Synthetic's general mathematical reasoning.

**Reconstruction is relative to an independent source logic:** The theorem statements start from externally supplied MLL proof-net structures and a fixed interpretation of their formula occurrences. This is mathematically important but should not be confused with generating all possible type/judgment formations from untyped syntax without external input.

**Observation mismatch to resolve:** The source says \(\Sigma_1\perp_A\Sigma_2\) when \(\operatorname{Ex}_A(\Sigma_1\cdot\Sigma_2)\) is strongly normalizing (Definition 58), hence **finite**. This is not exactly the “one output”, “root star” or **visibility** predicates encountered in Girard's IV and Eng–Seiller 2022. Treat each pole as independent until correspondence is established.

## 6. Cross-version contract table

| Feature | Girard I (2016) | Eng–Seiller (2020), **this paper** | ES2022 / Eng thesis (for later independent audit) |
|---|---|---|---|
| Basic diagrams | Trees | **Finite connected ray-injective graphs**; tree variant retained | 2022 simple ray-link versus thesis ray-injective occurrence conditions; do not mix |
| Stars / variables | Uniform same-variable sets and non-matchability | Nonempty finite **ray multisets**, variables star-local; no Girard-I restriction | More general ray grammar and further occurrence/indexing changes |
| Terms | Objective prefix colours | **Prefix signed colours only**; neutral first-order argument terms | Source-specific handling of nested signed colours |
| Source constellations | Finite | Countable **possibly infinite** multiset | Indexed-source variants |
| Correctness | Strong unification + normalization conditions | Each correct diagram requires **free ray** + **joint MGU existence** | Multiple competing formulations |
| Normalization | Finite correct diagrams, no correct closed | **Finite output constellation** `Ex`; discards incorrect/closed diagrams | Abstract / interactive / concrete variants need comparison |
| Correctness of logic | finite gabarit and cut adequation | switching-ordeal output (MLL) and finite-output pole (MIX) | 2022 distinct finite/one/root poles |
| Execution identity | Trees / production structure | **Diagram occurrences** with multiset outputs; quotient not exhaustively settled | Eng thesis counts equal residuals by producing diagrams; interactive case open |

Table cells about versions **outside the 2020 paper** are **comparison pointers based on the separately tracked primary audits**, not cross-version translation theorems.

## 7. Next falsifiable experiments (proposals, not source theorems)

1. **Source-to-source preservation:** encode a restricted Girard-I tree diagram and its tests into a 2020 *tree-like* ray-injective diagram. Explicitly preserve **port identity, correct/saturated witnesses, scoped MGU and residual output**, or give a minimal obstruction. Do not claim equivalence from visual similarity or reusing term constructors.
2. **Witness-preserving staged execution:** independently model the **A-components / B-components decomposition**, prove the correct inverse by **removing B edges first**, then establish saturation and actualisation transport for a bounded fragment. Prove or falsify the one-to-one correspondence of producing diagrams and their multiplicity. An equality of the one three-star example is insufficient.
3. **Source-order semantics gate:** specify either raw-ray preorder + α-quotient or another admitted strict specialization notion before formalizing Definition 61's `location`. Determine whether the printed ordering ambiguity materially affects Theorems 68–70.
4. **Independent MLL ordeal:** implement one tiny external proof-structure switching checker; test one Danos–Regnier tree and one cyclic switching independently of the stellar encoding. Compare with Theorem 55's predicted output **and** Corollary 56's weaker strong-normalization pole.
5. **Contextual observation:** distinguish the finite-output \(\perp_{\rm fin}\) pole of this paper from unique-output, root-output and Girard-IV visible-proof predicates in the same source-calibrated examples. This feeds #58 B1/C/D, without changing their priority ordering.

### Verdict

**Established by this audit:** exact original source grammar, ray-injective connected graph definition, distinct execution/strong-normalization contract; the labelled MLL theorems and their qualifications; the 3-star positive staged example; the correct saturated source cycle refuting two informal source examples; two independent elementary formulation diagnostics (Theorem 30 inverse deletion and Definition 60 antisymmetry).

**Not established:** unrestricted Theorem 30 (the published proof is a sketch, and the statement is false as printed: §2), unconditional source-to-source or later-edition correspondence, complete algorithm for arbitrarily large/infinite output families, proof-net completeness outside stated **MLL+MIX proof-like fragment**, full first-order mathematics or dependent judgment semantics.

**Next reading:** Eng–Seiller [2022, *Multiplicative Linear Logic from a Resolution-Based Tile System*](https://arxiv.org/pdf/2207.08465) line-by-line against this fixed 2020 source contract, particularly Definitions 2.11, 2.16, 2.21–2.27 and the proof dependencies of Theorems 2.25, 3.18, 4.19, 4.31, 5.20–5.21, 6.7 and 6.11–6.12. Keep independent Lean assertions and printed hypotheses separate.
