# Girard IV: behaviour, visibility and the limits of system-free logical adequation

> **Archive.** Notes, scripts and Lean code that this note cites and that are no longer in the repository are kept at the archive tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), and its links to them point there.

**Primary-source audit · 20 October 2026**

**Version pinned:** Jean-Yves Girard, [*Transcendental Syntax IV: Logic Without Systems*](https://girard.perso.math.cnrs.fr/trsy4.pdf), **author-hosted PDF dated 24 January 2022**, 25 PDF pages including references, §§1–5 and Appendix A. The work also has a **2020 LNCS publication**; this study checks the **2022 author-hosted revision**, not an unverified word-for-word identity with the 2020 chapter. Page references below are the printed PDF page numbers (equal to 1-based PDF pages in this file).

**Governance:** [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) covers primary reading; [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) remains the **sole canonical A–D research-priority and exit-gate tracker**; [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) records independently established source-fidelity discrepancies; [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) tracks Lean theorem provenance. Read after the Girard I–III audit PRs [#100](https://github.com/synthetic-research/transcendental-syntax/pull/100), [#101](https://github.com/synthetic-research/transcendental-syntax/pull/101), and [#102](https://github.com/synthetic-research/transcendental-syntax/pull/102), which may still be open.

**Evidence status:** Direct inspection of the author-hosted primary PDF, including typeset pages for the title/definitions, the second-order candidate and arithmetic constructions, and the appendix; source statements and proof sketches are separated from our own reasoning. The local weight inequality below is independently proved by elementary case analysis and checked by bounded enumeration; this does **not** verify Girard's unrestricted design normalisation, behaviour interpretation, second-order arithmetic or all the paper's proofs. **No Lean theorem** and **no cross-source equivalence** are asserted.

## 1. What "logic without systems" actually claims (§§1–2, pp. 1–8)

### 1.1. Four "leakages" in the BHK programme

Girard reframes the Brouwer–Heyting–Kolmogorov functional reading of proof through four issues:

1. **Emptiness (§1.3):** if absurdity has *no proof-shaped inhabitants at all*, the set-theoretic empty function can make a negation appear vacuously inhabited. Girard instead permits **designs** even for absurdity, but distinguishes those designs from **visible/true proofs**.
2. **Operationality (§1.4):** BHK speaks of functions without settling if they are computable functions or set-theoretic graphs. Girard replaces the source of application by interacting **designs** (the constellations from Girard I, renamed): normalisation/merging is an operation that may **diverge**. This paper does **not** thereby equip arbitrary designs with a total composition law or a canonical category of inputs and outputs.
3. **Language (§1.5):** preselected formula grammar is replaced by **behaviours** formed through orthogonality and double orthogonality. This allows, in principle, many more propositions than any fixed countable grammar.
4. **Usine (§1.6):** an unrestricted correctness criterion generally requires **infinitely many tests**. Finite batteries occur only in special cases. Girard delegates the resulting infinitary membership judgments to ordinary **set theory**, accepting its incompleteness and possible unknown judgments.

This is **not** a theorem that all syntax has finite, decidable correctness tests. It is a programme separating external mathematical certification from the normalisation that an interactive object actually performs.

### 1.2. "Without systems" does not mean without a metatheory

Section 2.1 **explicitly relies on set theory** to define and verify abstract tests. Section 2.2 proposes an extensible **toolbox**: untyped designs annotated externally with behaviours to which mathematical reasoning shows they belong; they can subsequently compose through cut-like interaction. Section 2.3 distinguishes:

- **Epidictic certainty:** justified in ordinary mathematics, thus reasonable but not absolute.
- **Apodictic certainty:** the ideal of absolutely indisputable finite demonstration, which Girard rejects as generally attainable for unrestricted behaviours.

The source also takes a controversial stance on the nonempty-domain assumption for first-order quantification (§§2.3–2.4). This is a **foundational choice**, not a refutation of the soundness of standard FOL **under its explicit nonempty-domain semantics**. See below for why the 2022 arithmetic language actually *does* contain a designated closed individual.

**Architectural consequence (ours):** a mathematical-object substrate, an interaction semantics, an external authority for membership and a claim of justified future use are distinct. Source "toolbox" is a conceptual proposal, **not** an agent API or automatically a proof assistant design.

## 2. Orthogonality and behaviours are one layer, not the whole story (§1.5, p. 3–4)

Let \(\mathcal D\) be the space of **designs**, and let \(P\perp T\) mean the design \(P\), when merged with test \(T\), normalises to the stipulated successful form. In this paper's notation, orthogonal of a family is written \(\sim P\).

The induced closure is

\[
P^\perp=\{T:\ \forall d\in P,\ d\perp T\},\qquad
P^{\perp\perp}=(P^\perp)^\perp.
\]

**Definition 1:** a **behaviour** \(\mathcal G\) is a **nontrivial** biorthogonally closed set of designs,

\[
\mathcal G=\mathcal G^{\perp\perp},
\quad \mathcal G\ne\varnothing,
\quad \mathcal G^\perp\ne\varnothing.
\]

Nontriviality is a real hypothesis; neither arbitrary subsets nor empty-orthogonal closures automatically qualify. At this point **membership in a behaviour is not the same as truth**.

The source argues this definition avoids fixing one deductive language in advance. It does **not** show for every arbitrary, user-authored syntax how to construct a unique behaviour, compute the entire polar, or establish substitution/contextual congruence. Girard states that the unrestricted preorthogonal is usually infinite (§1.6).

### A separate truth judgment (§3.2, pp. 8–9)

**Definition 4:** a behaviour \(\mathcal G\) is **true** if it contains a **visible design**. It is visibility of the *design* that first distinguishes what counts as a genuine proof, not raw membership.

The paper imposes two targets on visibility:

- **Cut preservation:** visible proofs that can be composed should yield a visible result.
- **Consistency:** some behaviour, in particular the specially defined absurdity, must have **no visible inhabitant**.

Girard distinguishes **classical negation** \(\mathcal G\Rightarrow 0\) from **linear orthogonality** \(\sim\mathcal G\): his examples permit **self-dual behaviours** whose members include visible designs, without thereby asserting classical inconsistency. The source explicitly denies that this notion of proof visibility can be reduced to ordinary compositional Boolean truth tables.

**Boundary:** Definition 1's double-orthogonal closure alone says nothing about which designs are visible. A model supplying only \(\mathcal G=\mathcal G^{\perp\perp}\) has **not implemented the paper's truth notion**.

## 3. The weight model of visibility and a checked local lemma (§§3.3–3.6, pp. 9–13)

### 3.1. Multiplicative partition calculation

Girard permits generalized proof-net axiom blocks with \(k>0\) literal ports. A proof structure with \(N\) literal occurrences defines a partition \(P\) into axiom blocks; each Danos–Regnier switching supplies another partition \(T\). Correct switching requires their bipartite incidence graph to be **connected and acyclic**. With \(n=|P|\) and \(m=|T|\), this gives

\[
n+m-N=1,\qquad (2n-N)+(2m-N)=2.
\]

The *axiom-side* weight is \(2n-N\), decomposed into a **local axiom-block weight** \(2-k\). **Definition 5:** a design \(P\) is **visible** if its weight is nonnegative, \( |P|\ge0\). The ordinary two-port identity link has weight 0. A generalized ternary axiom block has weight \(-1\): Girard uses it to explain why a triple par \(p\parr q\parr r\) can be nonvisible while a compound using it may be visible. This is *his example under his extended proof-net rules*, not a general theorem that conjunction in any semantics behaves this way.

### 3.2. Objective and subjective axiom blocks

Section 3.4 introduces separate objective/subjective atom kinds, each preserved by negation. If \(k\) objective and \(\ell\) subjective atoms occur in one generalized axiom block, its weight is

\[
w(k,\ell)=
\begin{cases}
2-k & \ell=0,\\
-k & \ell>0.
\end{cases}
\]

Thus **any** nonzero subjective occurrence switches the block's weighting convention: the number of subjective occurrences itself does not contribute further negative weight. Girard uses this rule to propose two **self-dual but inequivalent** constants **フ (fu)** and **ヲ (wo)** (§3.4), both admitting visible designs.

**Cross-paper warning:** Girard IV explicitly says the set of old **épures** from Girard III corresponded to the special weight-zero cases \(k=2,\ell=0\) or \(k=0\); Girard IV's *visibility* permits more general axiom blocks. **Do not identify "épure" and "visible" across editions.**

### 3.3. Independently reconstructed local cut-weight inequality

This is **our elementary lemma using Girard's stated weight formula**, not a new source theorem about all normalisation.

Take two axiom blocks being locally fused along a complementary pair of *the same* objective/subjective kind. Let \((k,\ell)\) and \((k',\ell')\) describe the remaining objective and subjective ports **after removing the cut pair**. The combined post-fusion block has \((k+k',\ell+\ell')\).

If the cut pair is **objective**, the before-sum is
\(w(k+1,\ell)+w(k'+1,\ell')\). If the pair is **subjective**, it is
\(w(k,\ell+1)+w(k',\ell'+1)\).
In all cases,

\[
w(k+k',\ell+\ell')\ge
\begin{cases}
w(k+1,\ell)+w(k'+1,\ell') & \text{objective cut},\\[1mm]
w(k,\ell+1)+w(k',\ell'+1) & \text{subjective cut}.
\end{cases}
\]

**Proof by the source's cases:**

| Pair kind | Other subjective ports | After − before |
|---|---|---:|
| Objective | \(\ell=\ell'=0\) | 0 |
| Objective | exactly one of \(\ell,\ell'\) nonzero | 0 |
| Objective | both \(\ell,\ell'>0\) | 2 |
| Subjective | \(\ell=\ell'=0\) | 2 |
| Subjective | otherwise | 0 |

Every row follows by substituting the definition of \(w\). The inequality is valid for all **nonnegative integer** port counts. It uses the source's key constraint **objective ↔ objective and subjective ↔ subjective matching**, not arbitrary mixed cuts.

**Independent bounded diagnostic:** a standalone Python enumeration of both cut kinds and all \(k,\ell,k',\ell'\in\{0,\ldots,8\}\) checked **13,122** arithmetic configurations and found **zero** negative differences; 5,265 cases had gap \(+2\) and the others gap \(0\). Some enumerated numerical configurations need not correspond to admissible full proof nets, which is fine: the case proof establishes a stronger **local numerical** lemma. Neither this calculation nor the source's local argument establishes global termination, that any desired proof-net is correct, or general resource-preserving contextual congruence.

### 3.4. Scope of Girard's generalisation

Section 3.5 uses three generic instantiation tests for propositional variable \(X\):

\[
X=\text{fu},\qquad
X=\text{fu}\otimes\text{fu},\qquad
X=\text{fu}\parr\text{fu},
\]

with the corresponding dual substitutions for \(\sim X\). This restricts identity axioms in the source to appropriately paired variable occurrences, rather than assuming them by syntactic fiat. The sufficiency proof for this family is **not independently reconstructed here**.

Section 3.6 notes that general normalisation may **duplicate or erase** stars. The local weight model must therefore be tested **against the actual realised substituted contributing stars** \(P_T\) exposed by \(P\perp T\), not blindly applied to a frozen source vertex count. It says the intended test must anticipate the possible normalised interactions with arbitrary later contexts. Full predictive adequacy is **not** independently established by the finite check above.

## 4. Natural numbers: what is actually shown (§§4–5, pp. 13–22)

### 4.1. Two families, not a single arithmetic type

Girard classifies multiplicative combinations of the two self-dual constants under **linear equivalence**
\[
A\equiv B:=(A\multimap B)\,\&\,(B\multimap A),
\]
as in Girard III, not as term definitional equality.

- **Definition 6; Theorem 1 (§4.1):** for an expression containing **fu only**, set
  \[
  |\mathrm{fu}|=1,\quad |A\otimes B|=|A|+|B|,
  \quad |A\parr B|=|A|+|B|-2.
  \]
  Define \(\mathrm{fu}_n\) by suitable iterated tensor for \(n>0\) and par for \(n<2\), with \(\mathrm{fu}_1=\mathrm{fu}\). Girard states \(A\equiv\mathrm{fu}_{|A|}\), supported by induction **using source-stated linear equivalences**.
- **§4.2; Theorem 2:** any multiplicative combination with **at least one wo** is equivalent to a member of a distinct \(\mathrm{wo}_n\) family. Definition 7's general **weight formula is piecewise** for par: subtract 2 when one operand is wo-free, and subtract **0** if both contain wo. A bare integer weight therefore does **not** determine whether the normal form is fu-typed or wo-typed.
- **§4.3; Theorem 3:** the two series are claimed true for nonnegative indices and refutable for negative indices. The paper exhibits relations
  \(\mathrm{fu}_n\multimap\mathrm{wo}_n\multimap\mathrm{fu}_{n+2}\),
  while still distinguishing the series. Its truth/refutability claims depend on the paper's visibility/normalisation calculus, not merely on the ring of integers.

**Careful use of "zero":** §3.4 denotes **absurdity** by a formula involving a bang and the self-dual constants. In §5.1, the **numerical zero** is defined by \(\mathrm{fu}-\mathrm{fu}\), equivalent to \(\mathrm{fu}\parr\mathrm{fu}\). These are **different roles**, despite reused notation. Avoid treating the numerical zero as Girard's absurdity.

### 4.2. What changes relative to Girard III?

Girard IV's **first-order individuals** (§5.1) include the **closed** individual \(\mathrm{fu}\), with arithmetic operations

\[
t+u := t\otimes u,\qquad t-u:=u\multimap t.
\]

A consequence stated explicitly in §5.1: **\(\forall\Rightarrow\exists\) holds in this language**, because a closed witness \(\mathrm{fu}\) is present. Contrast Girard III's deliberately **empty-closed-individual** programme. This is **not** an inconsistency between proofs; it is a **deliberate change of the quantified domain and witness grammar**. An account of Girard's equality/quantifier programme that mixes their existence conclusions without naming this difference is unsound.

The basic predicates are
\[
t\le u := t\multimap u,\qquad t=u :=(t\multimap u)\,\&\,(u\multimap t).
\]

The source derives additive associativity and a version of Peano's third axiom for **nonnegative numbers**. It explicitly says **the full fourth Peano axiom is missing** in the first-order fragment (§5.1), proving only a **successor-qualified** case (Theorem 4). A **pointwise proof for each integer** is not a single common design across \(n=0\) and \(n>0\) (last paragraph of §5.1). **This is a concrete limit on treating a family of individually checkable cases as one uniform proof.**

### 4.3. Second-order quantification, recurrence and product

**§5.2, Definition 8:** instead of enclosing a whole potentially infinite behaviour inside a syntactic witness, an existential carries a pair of **orthogonal tests** \(T+U\); candidate behaviours \(\mathcal G\) must contain \(T\) and have \(U\in\mathcal G^\perp\). Girard proposes an **existential as biorthogonal closure of a union** of instances and **universal quantification as intersection** of behaviour instances (eqs. (7)–(8)). Because both tests \(T,U\) are supplied, the author argues an empty orthogonal is excluded. These are **source constructions, not proofs that all candidate membership problems are computable**.

**§5.3:** natural-number membership is reconstructed in Dedekind/inductive style by quantifying over predicates containing the numerical zero and closed under addition of fu (eq. (10)). For parametric candidates, the author requires a **family \(\mathcal G_{m,n}\)** with contravariance in the negative parameter and covariance in the positive parameter (eq. (12))—not one context-free type family. The precise binding/variance and base-test relation are source-level obligations for any formal translation.

**§5.4:** multiplication is given by **second-order graph recurrence** (eqs. (13)–(22)), and the author argues existence and uniqueness from recurrence. This is a proposed reconstruction using **second-order quantification**, not a definition available already in the first-order fragment. The full induction/parametric-candidate semantics of these claims has **not** been verified in this study, and the correctness of every equation in the printed recurrence remains to be checked against the typeset page. Do not promote a particular displayed recurrence line to Lean theorem without that audit.

**Scope verdict:** the paper constructs an interesting selected arithmetic theory from specific self-dual behaviours and external set-theoretic reasoning. It **does not** independently derive a general theory of dependent mathematical types, identity types, contextual substitution and comprehension for arbitrary mathematics.

## 5. Appendix A: a finite *sufficient* battery is not complete (§A, pp. 22–24)

The appendix makes a distinction central to a practical mathematical editor:

- **Usine:** external predictive checking, compared with Church-style typing.
- **Usage:** behavioural meaning of what designs actually do, compared with Curry-style typing.
- **Adequation:** a separate, generally infinitary justification that the predictions remain sound under use.

When a behaviour \(\mathcal G\) has no finite full preorthogonal, Girard suggests taking a **finite preorthogonal of a *subbehaviour***. Such a battery can be **sufficient but not necessary** for membership in the larger intended behaviour (§A opening).

**Identity (§A.1):** the author uses three generic instantiations (fu; fu⊗fu; fu⅋fu, paired with their linear duals) as **sufficient identity tests**, but says they **fail** on some \(\eta\)-expanded correct identities. The tests are intentionally *incomplete*. Also, the two halves are not independent: the test chosen for \(A\) constrains the test chosen for its dual.

**Existence (§A.2):** Girard extends this sufficient-testing idea to an existential proof with a paired witness and uses set-theoretic **comprehension** and a substitution lemma borrowed from the prior System F construction. Hence a finite test is **not** by itself a full, foundationally self-contained proof of the universal claim.

**Consequence (ours):** finite structural validators may safely certify **a sound subset** while rejecting or leaving unresolved some actually acceptable mathematical objects. Any product contract should separate **sound acceptance** from **completeness of recognition**; neither follows merely from finite testability. A checker that returns "not certified" need not assert "mathematically false."

## 6. What is still missing: independent theorem and correspondence gates

| Primary-source statement | This study's evidence | Follow-up obligation |
|---|---|---|
| Behaviour = nontrivial biorthogonal closure (§1.5) | Source definition directly read | Give an explicit, execution-derived orthogonality satisfying required closure properties in a chosen source calculus |
| Testing may be infinite (§1.6, §2) | Explicit author limitation | Identify source-defined **finite sufficient** fragments and compare them to true semantic membership |
| Visibility separates genuine proof from design (§3.2) | Source definition directly read | Define an independent observation with both cut preservation and at least one nonvisible behaviour |
| Axiom-block visibility (§§3.3–3.4) | Source formula + **proved elementary local numerical inequality**, bounded 13,122-case check | Prove external proof-net switching/cut correspondence and full normalization hypotheses |
| Fu/Wo arithmetic classification (§4) | Source theorems/proof sketches directly read | Check canonical-form and linear-equivalence derivations independently in a chosen logic |
| Closed fu witnesses (§5.1) | Source statement directly read | Compare precisely to Girard III's no-closed-individual semantics |
| Second-order candidates and induction (§§5.2–5.3) | Source definitions/recurrence read | Formalize covariance/contravariance, base tests, substitution and comprehension obligations |
| Multiplication (§5.4) | Source displayed argument read, **not fully verified** | Independently check every recurrence formula and the existence/uniqueness derivation |
| Finite sufficient batteries (§A) | Source qualification and identity counterexamples directly read | Construct a concrete accepted-by-behaviour / rejected-by-finite-battery witness in a faithful restricted model |
| Cross-edition Girard IV ↔ Eng execution | **No correspondence claimed** | Prove translation/observation preservation or give a distinguishing counterexample |
| General dependent mathematical meaning | **No theorem claimed** | External contextual-adequacy/reindexing gate #58 Track D, not inherited from biorthogonality |

## 7. Strongest falsifiable next studies

These are **our proposals**, not theorems asserted by Girard:

**Experiment V1 — finite checking vs actual behaviour:** fix a source-calibrated family of finite structural batteries \(B\), compare “passes \(B\)” to actual membership in \(\mathcal G\) and to visibility. Check soundness \(\operatorname{Pass}_B(d)\Rightarrow d\in\mathcal G\) and find an \(\eta\)-expanded \(d\in\mathcal G\) that \(B\) rejects (source Appendix A.1 suggests this boundary). Precisely distinguish *not certified* from false.

**Experiment V2 — observational congruence:** supply external contexts \(T\), appropriate tests \(O\), and an abstraction \(I\). Ask whether \(I(P)=I(Q)\) implies identical future observed results. Include the **visibility/weight status** and **witness multiplicity/provenance** as candidate information, only after proving they affect the chosen observations. Connect to #58 B1.2 / #64.

**Experiment V3 — source-to-source bridge:** select one finite Girard-IV visibility instance, one independently specified proof net, and a source-qualified ES2022 or Eng-thesis execution diagram. Prove all three relevant translations preserve the **same stipulated observation**, or exhibit an obstruction. Matching pictorial star diagrams or one formula weight is **not** enough.

**Experiment V4 — judged mathematical context:** distinguish (a) a syntactically admissible object, (b) an internally normalized residual, (c) external behaviour membership, (d) finite-sufficient visibility, (e) a theorem asserting safe future substitution/usage. Test compositional preservation rather than treating five different predicates as one "valid" status. This belongs to #58 D, not to a new architecture milestone.

### Research conclusion

Girard IV offers a **new truth/visibility criterion**, a **behavioural semantics** that can rely on **infinite tests and set theory**, and a **selected arithmetic reconstruction**. The paper does **not** prove that arbitrary stellar execution yields these behaviours, that all acceptable objects have finite necessary-and-sufficient certificates, that proof comparison is decidable, or that unrestricted dependent mathematical meaning follows.

The principal gain for Synthetic is **a sharpened epistemic separation**: interaction, orthogonality, truth/visibility, external authority and adequate future use are different mathematical obligations.

**Next major primary-source audit:** compare the **2020 Eng–Seiller** admissibility/execution contract to Girard I/II/IV; then read the **2022 Eng–Seiller** theorem proofs line-by-line under a single fixed notion of input, observation and counted output. A separate Girard-IV arithmetic proof audit remains open under #99. Avoid another code architecture refactor as a substitute for a theorem or counterexample.
