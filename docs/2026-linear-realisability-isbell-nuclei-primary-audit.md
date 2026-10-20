# 2026 primary-source audit: linear realisability, implicative algebras and Isbell nuclei

**20 October 2026 · Literature tracker [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99)**

**Source A:** Alexandre Lucquin, Luc Pellissier and Thomas Seiller, [_Linear Realisability and Implicative Algebras_](https://arxiv.org/pdf/2602.06576v1), **arXiv:2602.06576v1, 6 February 2026, 14 PDF pages**. Read Definitions 1–11, 19–27, 35; Propositions 34, 36–37; Theorem 39; Theorem 52; and relevant §4–5 qualifications from the primary PDF.

**Source B:** Juan Luis Gastaldi, Samantha Jarvis, Thomas Seiller and John Terilla, [_A Calculus of Types in Isbell Nuclei_](https://arxiv.org/pdf/2606.03369v1), **arXiv:2606.03369v1, 2 June 2026, 43 PDF pages**. Read Definitions 11, 22, weighted orthogonality/Isbell profile definitions; Proposition 12, Theorem 21, Example 27, Lemmas 28–29, 35, Proposition 36, and the unit/residual laws in §§6–7 of the primary PDF.

**Evidence standard:** Original arXiv PDF text was read directly. Web PDF **screenshot rendering was attempted but returned errors** for both publications, so symbol-level ambiguities requiring the printed page should not be pronounced resolved. All numerical checks in the companion script were executed and passed locally, but are **not Lean theorems**, whole-paper proof verifications, proof of these authors' logical models for arbitrary computation, nor a construction of an associative **stellar execution**. We distinguish (**S**) what papers claim/define, (**M**) independent calculations/proofs, and (**H**) bridges proposed for the stellar research.

**Tracking:** [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) owns primary-source coverage; **[#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) alone owns the A–D proof/counterexample research priorities**; [#30](https://github.com/synthetic-research/transcendental-syntax/issues/30) is source-fidelity ledger; [#17](https://github.com/synthetic-research/transcendental-syntax/issues/17) is Lean theorem provenance. Cross-source comparison is in [PR #109](https://github.com/synthetic-research/transcendental-syntax/pull/109). **No new priority roadmap** is proposed here.

## 1. Source contracts: one abstract algebraic foundation, two nonidentical hypotheses

| Required datum | Source A, 2602.06576v1 | Source B, 2606.03369v1 |
| --- | --- | --- |
| Computational carrier | **Def. 10:** set P and **associative** total operation Ex : P × P → P | **Def. 11:** set C and **associative** total operation Ex : C × C → C |
| Measurement | **Def. 10:** primitive binary map μ : P × P → Θ, Θ a commutative group, required to satisfy **trefoil / 2-cocycle** | **Def. 11:** real-valued **unary** function p : C → R, with **derived** binary M(a,b)=p(ab)-p(a)-p(b) |
| Trefoil | **Assumption/axiom** μ(ab,c)+μ(a,b)=μ(a,bc)+μ(b,c) | **Proposition 12:** follows from associativity and the definition of M; M is the **coboundary δ(-p)** (Remark 13) |
| Weighted execution | **Def. 11:** projects (α,a)∈Θ×P, product (α+β+μ(a,b), ab) | **§3.2, Eq. (13):** weighted points (a,α)∈C×R, product (ab, α+β-M(a,b)) |
| Orthogonality | **Def. 11:** project weights α+β+μ(a,b) belong to a chosen **pole** U⊆Θ | **Eq. (13):** α+β≤M(a,b); **left and right** oriented complements |
| Result about types | **Prop. 37:** type lattice/application from any linear realisability situation. **Thm. 39:** a **consistent linear implicative algebra** from nonempty types only with **additional symmetry/identity/exchange assumptions** | **Thm. 21:** weighted left/right biorthogonal types are **Isbell nuclear fixed points**; **Prop. 36:** associative **middle-type** product, requiring the given associative base execution |
| Units and commutativity | **Thm. 39:** requires elements id, τ (respectively identity and exchange) with exact equation and measurement conditions; paper additionally discusses symmetric/localized models | **No unit for Thm. 21 or Prop. 36**. Unit of middle product in Prop. 39 requires a two-sided **unit of base C**; middle operation generally **noncommutative** |

**Crucial positive result of Source B:** Starting with **any associative base execution** and **any real-valued p** (no compatibility demanded), Theorem 21 identifies the left/right biorthogonal type construction with the associated enriched Isbell nucleus. This identifies **types**, not implementation of a missing associative execution. Theorem 21 does **not** itself make the naive closed product associative.

**Source A's Theorem 39 is conditional:** the paper explicitly adds a symmetric condition and special **id** and **τ** satisfying equations for Ex and the measurement. Its displayed theorem wording appears as “measurement Ex is symmetric”; the symbols should be checked in the rendered typeset version before quoting that as a precise syntactic erratum. Either way the adjacent hypotheses clearly **are not automatic** from a set of programs plus arbitrary associative Ex and cocycle μ. Prop. 37 is the weaker unconditional part of the representation. **Thm. 52** then derives ordinary implication from an **additional exponential operator** !, not from linear execution alone.

The paper contains visible authorial **TODO notes** in the v1 text around Prop. 36 and §4.2; those are editorial/review-status signals, not by themselves counterexamples to the formal theorems. The source does **not** establish that arbitrary stellar diagrams have the necessary id, τ, exponential or even total associative execution.

## 2. S/M: the coboundary derivation is elementary but conditional on base associativity

For associative (C,⋅), p:C→R and M(a,b)=p(ab)-p(a)-p(b),

\[
M(a,b)+M(ab,c)
=p(abc)-p(a)-p(b)-p(c)
=M(b,c)+M(a,bc).
\]

**Independent proof:** expand the definitions and cancel p(ab), p(bc); use (ab)c=a(bc). This checks **Source B Proposition 12** and supplies a source-qualified sufficient condition for **Source A Definition 10**, by setting Θ=R, μ=M. It does **not** prove associativity for binary stellar normalisation \(\operatorname{Ex}(\Phi\uplus\Psi)\), whose unrestricted failure is already given by Eng–Seiller 2022 Figure 32.

### S/M: the assumptions are *not* equivalent (an explicit non-coboundary cocycle)

**Source A permits all 2-cocycles**, not only those obtained from a unary p. To see the difference, let C=Z² under coordinatewise addition, Θ=R and

\[
\mu((x_1,x_2),(y_1,y_2)):=x_1y_2.
\]

**Independent proof:** bilinearity gives
\(\mu(x,y)+\mu(x+y,z)=\mu(x,y+z)+\mu(y,z)\); thus μ satisfies trefoil. It is **not** \(p(x+y)-p(x)-p(y)\) for any function p:Z²→R, because any such coboundary is symmetric when addition is commutative, while
\(\mu((1,0),(0,1))=1\ne0=\mu((0,1),(1,0))\).

**Bounded computational corroboration:** 15,625 triples with vectors drawn from \(\{-2,-1,0,1,2\}^2\) satisfy trefoil. The proof above covers **all** vectors.

This realizes **Source A Def. 10** but not **Source B's M=δ(-p)** construction. It does **not** satisfy Source A Theorem 39's additional symmetry hypothesis; it is **not** presented as a full model of linear logic.

## 3. S/M: an exact weighted-project bridge between the two papers

**Our directly proved definition-level bridge**, conditional on the shared base C, Ex and **a derived real M**:

- Choose **Source A** weight group Θ=R, primitive μ=M, and pole U=[0,+∞).
- Send a **Source B** weighted point (a,α) to the **Source A** project \(\varphi(a,\alpha)=(-\alpha,a)\).

**Execution preservation:**

\[
\begin{aligned}
\varphi((a,\alpha)(b,\beta))
&=\varphi(ab,\alpha+\beta-M(a,b))\\
&=(-\alpha-\beta+M(a,b),ab)\\
&=\operatorname{Ex}_{A}((-\alpha,a),(-\beta,b)).
\end{aligned}
\]

**Orthogonality preservation:**

\[
(a,\alpha)\perp_B(b,\beta)
\iff\alpha+\beta\le M(a,b)
\iff-\alpha-\beta+M(a,b)\in[0,+\infty)
\iff\varphi(a,\alpha)\perp_A\varphi(b,\beta).
\]

This is an **exact isomorphism of the weighted execution formulas and the binary orthogonality relation on the shared special case**, *not* a proof of equivalence of all the later implicative algebra, **middle** types, derived categorical/nuclear constructions, or their different representation theorems.

**Finite verification:** On the source's 4-element monoid, check **144** pairs of weighted elements using weights \{-1,0,2\}; all 144 preserve both products and orthogonality. The displayed equations prove the general case symbolically.

## 4. S/M: reproduce **Example 27** and the failure of closed-product associativity

**Source B Example 27 (§5.2, PDF pp. 18–19)** uses the associative **four-element monoid** C={e,a,c,d} with rows/columns e,a,c,d:

| ⋅ | e | a | c | d |
| --- | --- | --- | --- | --- |
| e | e | a | c | d |
| a | a | e | c | d |
| c | c | d | c | d |
| d | d | c | c | d |

and p(e)=0, p(a)=-3, p(c)=1, p(d)=4.

The induced measurement is **asymmetric**:

\[
M=
\begin{pmatrix}
0&0&0&0\\
0&6&3&3\\
0&6&-1&-1\\
0&0&-4&-4
\end{pmatrix}.
\]

**Independent checks** (companion stdlib Python microcheck):
- Enumerated **all 64 triples** for associativity of the displayed monoid and **all 64** corresponding 2-cocycle equalities.
- Reconstructed the **Isbell left closure** on profiles \(f:C\to\overline{\mathbb R}\) from
\[
(M_*f)(b)=\inf_{a\in C}(M(a,b)-f(a)),\quad
(M^*g)(a)=\inf_{b\in C}(M(a,b)-g(b)).
\]
  For these finite integer/−∞ inputs, no ambiguous extended-infinity subtraction arises in a contributing minimum.
- Starting from principal seeds at c and a, recovered **exactly** the paper's profiles
\[
\ell_c=(-6,0,0,-6),\qquad
\ell_a=(-6,0,-4,-7).
\]
- Using the source's **raw product profile**
\[
\pi_{f,g}(w)=\max_{uv=w}\big(f(u)+g(v)-M(u,v)\big)
\]
  followed by left Isbell closure, reproduced
\[
\ell_c\odot_L\ell_a
=\ell_a\odot_L\ell_c=(-6,-3,-3,-6),
\]
  but
\[
(\ell_c\odot_L\ell_a)\odot_L\ell_c=(-8,-2,-2,-8),\quad
\ell_c\odot_L(\ell_a\odot_L\ell_c)=(-5,-2,-2,-5).
\]

**Verdict:** exact bounded **independent reproduction** of published Example 27. Base execution is associative; weighted execution is associative by trefoil; **naive left-binary closed type product is not associative**. The two groupings yield unequal **closed** types with strict inclusion. This is **not** a contradiction; it is the paper's explicit reason to introduce middle types.

**Important cross-paper restriction:** M is **not symmetric**, and this monoid is not commutative. It therefore must **not** be claimed as an instance of **Source A Theorem 39** without further structure, even though its weighted-project formulas fit Source A's basic Definition 10/11. Source B's middle-type result is intentionally **noncommutative**, rather than requiring symmetry for full intuitionistic multiplicative linear logic.

## 5. S: middle types repair associativity *of closed types*, not a missing stellar product

**Source B §§6–7** introduces the *ternary measurement*

\[
M_3(x,b,z)=p(xbz)-p(x)-p(b)-p(z)
=M(x,bz)+M(b,z)=M(xb,z)+M(x,b).
\]

It declares a middle weighted point **orthogonal to an ordered pair of peripheral points** if their three weights sum to at most \(M_3\). **Lemma 28** relates this orthogonality to the two binary orientations, and **Lemma 29** proves the key shift

\[
aa'\perp_{\mathrm{mid}}(x,z)
\iff a\perp_{\mathrm{mid}}(x,a'z)
\iff a'\perp_{\mathrm{mid}}(xa,z).
\]

**Lemma 35** uses that shift to identify complements of partially closed products. **Proposition 36** proves
\[
A\odot B=\operatorname{cl}_{\mathrm{mid}}(AB),\qquad
(A\odot B)\odot C=A\odot(B\odot C).
\]

The closure recognizes a term's effects **with both a left and a right environment**. This supplies **associative middle *type* composition assuming the base operation is associative**. **It does not turn a nonassociative source operation into an associative one.** The source explicitly requires a separate **unit** for Proposition 39; oriented residuals exist with the source's middle-type closure and give the Lambek calculus in Propositions 46–48.

**Theorem 21** is the distinct **binary** result: Isbell nuclear points \( (f,g)\) correspond to paired left/right biorthogonal **types** via the weighted-subset/profile maps. It does not identify the **middle** nucleus with the same binary nucleus, nor make the peripheral product associative.

## 6. Why no unrestricted stellar model follows

### Distinct operations and domains

The algebraic papers begin with **one total associative operation**
\[
E:C\times C\to C.
\]

By contrast the concrete stellar material has:
- **unary** execution \(\operatorname{Ex}(\Phi)\) defined via saturated diagrams;
- a **derived binary** operation \(E_{\star}(\Phi,\Psi)=\operatorname{Ex}(\Phi\uplus\Psi)\);
- **source-explicit failure of unrestricted binary associativity** (ES2022 Figure 32), and partial pre-execution/confluence results only under **no-interference** or other source-selected restrictions;
- several inequivalent observations \(\perp_{\mathrm{fin}},\perp_1,\perp_R\), and unresolved equal-output multiplicity, subjective polarity and infinite execution.

The 2026 theorems **cannot** be invoked on unrestricted \(E_\star\): their *first prerequisite* is unverified or fails outright in the given calculus. The 2026 papers also **do not provide a source-specific real-valued measurement** of stellar normal forms; choosing a measurement (e.g. complexity, cost or output-size) would be a **new definition** requiring totality, finiteness and representation-invariance.

### A misleading trivial fit

Raw constellation **disjoint union** \(\uplus\) is associative up to canonical isomorphism; after a suitable quotient it can be a monoid, with any chosen p (for example squared inventory size). This **might formally satisfy** Source B's minimal abstract hypotheses, but it intentionally **does not compute stellar interaction**. Thus mere construction of *some* associative carrier from the underlying constellation inventory is **not evidence** that source stellar execution admits a faithful linear realisability / Isbell interpretation.

### The right proof obligation (H, not a published theorem)

Fix *one* of the actually source-justified stellar fragments, and provide:

1. **Carrier and closure:** objects closed under the chosen binary operation and under all permitted **testing contexts**, with precise α/diagram/witness/output equivalence.
2. **Totality and associativity:** prove \(E(E(x,y),z)=E(x,E(y,z))\) on those objects, perhaps after an **explicit** observational quotient, and **show that quotient is a congruence**. Noninterference on one triple is not closure of a whole algebra under iterated composition.
3. **Measurement:** construct p: C→R or μ:C×C→Θ and prove it is well-defined on quotient states, with trefoil where primitive; use a measured quantity sensitive to the *chosen observations* rather than an arbitrary inventible map.
4. **Truth and compositional observation:** show that the model's weighted orthogonality / middle-context tests preserve the **source-selected stellar poles** or an independently justified semantics of future use. Distinct binary poles in PR #109 do not coincide by nomenclature.
5. **Only afterward:** apply the exact theorems of Source A and B, each with their own added symmetry/exchange/unit/strictness hypotheses. This is a **falsifiable bridge**, not an architecture commitment.

The targeted cornerstone for Synthetic is the contextual-sufficiency test already proposed under #58 D:
\[
I(\Phi)=I(\Psi)
\;\Rightarrow\;
\forall T \text{ admissible},\quad O(\Phi\uplus T)=O(\Psi\uplus T).
\]
**Middle types supply a mathematically meaningful *candidate form of contextual observation* (two-sided insertion), not a proof that Synthetic has identified the right interface I or user-intended mathematical judgment.**

## 7. Scope, confidence and reproducing the independent calculations

Companion [microcheck script](../scripts/linear_realisability_nuclei_microcheck.py) requires Python stdlib only. It checks **64 monoid triples**, **64 trefoil triples**, source's complete left-closure profile arithmetic and both sides of Example 27; **144 weighted-bridge pairs**; and **15,625 bounded triples** for the non-exact cocycle on Z². The non-exactness itself is proved algebraically by asymmetry, not merely sampled.

No claim of comprehensive proof verification of Theorem 39, Theorem 21, Proposition 36, the noncommutative Lambek calculus, or any full stellar semantics. The first paper contains editorial TODO markers, and visual-PDF verification was unavailable this pass. **Primary-source statements, derived mathematical checks, and candidate stellar bridges remain clearly distinguished.**

**Independent substantive conclusion:** The two 2026 works **extend our mathematical toolkit**, notably by identifying a minimal **Isbell fixed-point semantics** and the necessity of **two-sided contextual closure**. They **do not** close #58's A/B0/B1/C/D source semantics or convert unrestricted stellar computation into the assumed associative algebra. The most promising next experiment is to test **a genuine no-interference-closed stellar fragment** for associative execution and observational congruence; failure is a valid scientific outcome. Do **not** do another architecture refactor instead of constructing or refuting that bridge.
