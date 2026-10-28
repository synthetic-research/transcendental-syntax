# Subjective fusion: polarity reversal, substitution and operational unification

> **Dated note (19 October 2026):** written before #258 removed `PolaritySubstitution`. Its substitution law is `SourceDualDescent.opposite_subst` (`RayDuality`), which the Lean evidence below links to; see the [blueprint](module-ownership-blueprint.md) for current names.

> **New four-rule proof gate (19 October 2026):** The [standalone Open/Clear/Orient/Replace semantic audit](polarised-unification-four-rule-audit.md) now explicitly defines three candidate satisfaction relations and gives a complete rule-by-rule matrix. Under **strict recursive compatibility**, both *Clear* and *Replace* are **not sound** (Replace has an unsatisfiable-to-satisfiable two-equation example). Under **literal syntactic equality**, polarised *Open* is not sound. **Erased equality** preserves individual rewrites but makes the unchanged compatibility-guarded algorithm incomplete for some erased-solvable coloured equations. These are **statements about explicitly proposed semantics**, not refutations of the appendix's equality-only theorem or attribution of a new intended rule to Eng. Read that note before assuming a generalized `solution` semantics. 


**19 October 2026 · corrected primary-source mathematical audit · no new Lean theorem.**

> **Correction superseding the previous revision of this note:** The previous three-way table confused (1) the **oriented equation used to witness opposite-ray duality** with (2) the **substitution obtained from it**, and labelled one orientation "pointwise unification". That was too strong. A polarity-opposite term constructor does **not** commute with substitution by internally coloured terms. Moreover, the thesis's Appendix B.2.1 has a compatible-head **rewrite rule**, which directly explains the `+g(X)` result in thesis §49.50 without requiring an independent head-only calculus. The corrected statements below replace those earlier claims. Past discussions claiming three inherently separate calculi on this one-edge test are withdrawn.

## Sources and scopes (read directly)

- Eng–Seiller, [*Multiplicative Linear Logic from a Resolution-Based Tile System* (2022)](https://arxiv.org/pdf/2207.08465), **Definition 2.11, Proposition 2.12** (PDF p. 11); **Definition 2.21** (p. 14); **Definition 2.22, step (1)** and **Definition 2.23** (p. 15). Definition 2.11 defines ray duality by solvability of `r = op(r′)`; fusion's step (1) explicitly uses a **principal solution of the underlying (erased) equation**. Despite general nested-colour ray syntax, the text after Definition 2.2 (p. 9) says the paper itself uses prefix-coloured rays.
- Eng, [*An exegesis of transcendental syntax*, HAL v2 (2026)](https://hal.science/tel-04179276v2), the project's original uploaded 443-page PDF: **§48.2–48.3** (PDF pp. 229–230: compatible symbols and polarity reversal); **§49.7–49.9** (p. 234: α-unifiable duality); **§49.27** (p. 239: erasure of all colours in underlying equations); **§49.30** (p. 240: selected coloured-ray fusion); **§49.33–49.34** (pp. 242–243: diagram contraction versus erased actualisation); **§49.50–49.53** (pp. 246–247: internal-colour exposure); **Appendix B.1.1–B.1.12 and B.2.1–B.2.3** (PDF pp. 396–400: compatible-symbol unification extension, equality-domain proviso and unification rewrite rules).

A primary-source formula or example is marked **SOURCE** below; algebraic reasoning is **OUR DEDUCTION**. The 2022 and thesis calculi are not presumed identical.

## 1. Two operations that provably do not commute

Let \(\mathrm{op}\) reverse **every polarised symbol** in a ray, leave neutral function symbols fixed and act as the identity on variables. For substitution \(\theta\), define its *polarity-twisted* substitution \(\theta^{\mathrm{op}}\) by

\[
\theta^{\mathrm{op}}(x):=\mathrm{op}(\theta(x)).
\]

Then, by structural induction,

\[
\boxed{\mathrm{op}(\theta(t))=\theta^{\mathrm{op}}(\mathrm{op}(t)).}
\]

In general **the different equation**
\[
\mathrm{op}(\theta(t))=\theta(\mathrm{op}(t))
\]
is **false** when \(\theta\) maps a variable to a coloured term. For \(t=Y\) and \(\theta(Y)=+g(X)\), the two sides are respectively \(-g(X)\) and \(+g(X)\).

This is the source of the apparent orientation paradox. A substitution which solves \(\,r=\mathrm{op}(s)\,\) **as an ordinary syntactic equation** need not establish \(\,\theta(r)=\mathrm{op}(\theta(s))\,\) **after the same substitution is applied to both source rays**.

**SOURCE:** 2022 Definition 2.11 requires an existential solution of \(\,r=\mathrm{op}(s)\,\), not an assertion that every such solution makes the two post-substitution rays recursively compatible. The latter assertion is an unjustified strengthening of the source.

## 2. The thesis's one-edge experiment, calculated exactly

Use two separately scoped source stars with \(X\ne Y\):

\[
L=[-f(+g(X))],\qquad R=[Y,+f(Y)].
\]

The source §49.50 says fusing this pair exposes the formerly neutral ray as **\([+g(X)]\)**. We must distinguish four precise **calculations**, not label them interchangeably as three unifiers:

| Calculation | Equation/test | Substitution | Result on R's free ray |
|---|---|---|---|
| **E: erased underlying equality** (2022 Def. 2.21/2.22; thesis §49.27/49.34) | \(f(g(X))=f(Y)\) | \(Y\mapsto g(X)\) | \(g(X)\) |
| **O-right: syntactic equation \(L=\mathrm{op}(R_{\mathrm{selected}})\)** | \(-f(+g(X))=-f(Y)\) | \(Y\mapsto +g(X)\) | \(+g(X)\) |
| **O-left: syntactic equation \(R_{\mathrm{selected}}=\mathrm{op}(L)\)** | \(+f(Y)=+f(-g(X))\) | \(Y\mapsto -g(X)\) | \(-g(X)\) |
| **C: compatible-head *Open* rewrite** (a natural extension of thesis Appendix B.2.1 with §48.2) | compatible \(-f,+f\), then argument equation \(+g(X)=Y\) | \(Y\mapsto +g(X)\) | \(+g(X)\) |

**SOURCE:** Appendix B.2.1 specifically writes an `Open` step \(\{f(\vec t)=g(\vec u)\}\rightsquigarrow\{t_i=u_i\}\) when heads \(f\) and \(g\) are compatible. This is why **C** already reproduces the §49.50 example, without inventing an entirely new head-only definition. However, **Appendix B.1.3** explicitly assumes \(f\sim g\iff f=g\) *within the appendix*, and **B.1.9** defines a 'solution' by syntactic equality after substitution. Extending the algorithm's soundness/uniqueness claims to **nonreflexive** polarised compatibility is a separate, unproved semantic step.

### What a post-substitution *pointwise* compatibility witness actually is

Define \(t\,\mathcal C\,u\) for **fully instantiated** term trees with equal arities and corresponding function symbols compatible by thesis §48.2 at **every** constructor position; compare variables at corresponding leaves by identity (a proposed precise relation, not an explicit new source definition). Then:

- With \(Y\mapsto+g(X)\), the two selected rays become \(-f(+g(X))\) and \(+f(+g(X))\); the **inner** \(+g\) and \(+g\) symbols have the **same polarity** and are **not** compatible, so the instantiated rays are **not** related by \(\mathcal C\).
- With \(Y\mapsto-g(X)\), the selected rays become \(-f(+g(X))\) and \(+f(-g(X))\); both outer and inner heads have **opposite polarity**, hence are related by \(\mathcal C\).

So **O-right/C and actual pointwise compatibility do not have the same witnessing substitution**. The prior note's label "pointwise opposite-normalized unifier = \(Y\mapsto-g(X)\)" obscured this distinction; \(Y\mapsto-g(X)\) is a *post-substitution pointwise witness* and also solves the specific **O-left** normalized equation. It is **not** the output of the compatible-head Open rewrite here.

The two **oriented ordinary equations** are equisatisfiable, but their principal solutions are **different**, not merely α-renamings: \(+g(X)\) and \(-g(X)\) have different ground-level constructors.

## 3. Small lemma: existential duality symmetry does not make substitution direction irrelevant

For rays with disjoint variable supports, define \(\mathcal C\) as above and eligibility as required by the chosen source. One can prove by structural induction that

\[
t\,\mathcal C\,u \iff t=\mathrm{op}(u)
\]
for **already-instantiated** corresponding term trees (with identical variables at leaves).

By modifying the substitution images separately on the two *independently renamed* variable supports, an existential \(\mathcal C\)-witness can be converted into an existential solution of \(r=\mathrm{op}(s)\), and vice versa. This explains why the **existence** of a duality link can be symmetric under the 2022 Definition 2.11.

But **a specific solution of the oriented equation is not a witness of compatibility under that same substitution**, because \(\mathrm{op}\) and substitution fail to commute.

This separates:
1. **admission of an edge** (there *exists* a duality witness);
2. **the chosen operational substitution** (which can depend on the equation orientation);
3. **validation of substituted residual rays** (must be checked under the new rays' source duality predicate).

No published equivalence between these three processes is established merely by 2022 Proposition 2.12 (symmetry of the existential relation).

## 4. A narrower, stronger unresolved problem in the thesis

The source supplies all of these:

- §48.2: compatibility of opposite **polarised function symbols** as opposed to ordinary equality;
- §49.7: α-unifiability under that compatibility;
- §49.27: **ordinary colour-erased equations** for diagram correctness;
- §49.30: star fusion using \(\theta=\mathrm{solution}\{r_1=r_2\}\) written directly on **coloured rays**;
- §49.34: actualisation by the principal solution of the **erased entire problem**;
- §49.50: one-edge **operational** result exposing \(+g(X)\).

**OUR DEDUCTION:** the §49.50 output agrees with a compatible-head *Open* rewrite and with one orientation of the 2022 opposite-normalized equation, while the §49.34 erased equation on this input gives \(g(X)\). Neither of those observations alone establishes the intended scope of the thesis's §§49.35–49.38 contraction/actualisation equivalence.

A proper theorem requires (a) specifying which generalized-unification *solutions* satisfy which relation, (b) proving whether the operation is orientation-invariant or quotient-invariant, and (c) relating the coloured substitution/visible rays to the erased-problem substitution/actualisation **under the stated source hypotheses**. The one-edge example tests all three.

**Most immediate warning:** Appendix B.2.1's syntactic *Open* rewrite with a **nonreflexive head-compatibility relation** cannot simply inherit standard unification soundness from Appendix B.1.9. In this example its computed \(\theta(Y)=+g(X)\) does not make the substituted rays compatible at every depth. This is **not** a refutation of the appendix's ordinary-equality theorem, which explicitly restricts its default compatibility convention.

## 5. Consequences for the prior PR #26 tests

- **Three-vertex path:** its nondual residual is a **conditional theorem about the specifically erased-MGU step E**. Substituting a witness for a differently oriented opposite-normalized equation can produce a different coloured residual. **It is not a demonstrated counterexample to thesis §49.33–§49.38.**
- **Paired erased constellations:** show non-factorisation of **E-style residual validity** through erased inputs. They say nothing universal about an oriented coloured fusion rule.
- **Objective-fragment stability:** remains a conditional *algebraic* observation. The selected substitutions for objective linked rays can be taken in an uncoloured term language; there the polarity twist is invisible and source duality is stable given a global erased solution. This does not settle graph-contraction well-typedness or proofs for repeated templates/loops.
- **Subjective hyperexecution:** the thesis's §§49.50–49.61 *explicitly* require internally coloured rays to become exposed for later stages. Its iterated-execution definition can be stated denotationally independently of operational contraction, but the claimed example's output requires a chosen colour-sensitive computation beyond literal erased actualisation.

## 6. Proper next test (not a generalised implementation programme)

Formalise **just this one-edge distinction** independently in mathematical terms before attempting arbitrary source diagrams:

1. The source-compatible symbol relation and the precise inductive satisfaction notion for a generalized equation; prove if the thesis's Appendix B.2.1 rewrite is sound for it.
2. The relation between **two orientations** of 2022 opposite-normalized equations, including how their solution **sets**, not just solvability, transform via \(\theta^{\mathrm{op}}\).
3. A source-stated fragment where the coloured local operation and erased whole-problem actualisation agree on **observable residual rays**, or a minimal explicit example showing exactly which published premise is absent.
4. Only then revisit operational diagram contraction, source-quotient/index questions, and hyperexecution/observational adequacy. All PR #23 gates remain open.

**Status:** direct source comparison and elementary free-term calculation. The table was independently checked with immutable constructor/substitution/polarity operations; **no new Lean theorem claimed**. This note documents source ambiguities, not established authorial errata.


## 7. An even smaller ground diagnostic: *Open* followed by *Clear*

This test is **conditional on extending** Appendix B.2.1's printed `Open` rule to the §48.2 polarised signature. Let \(f,g\) be neutral bases and let \(+g\) denote a nullary positive symbol. Take the **fully ground** equation

\[
P_0=\{\;-f(+g)\stackrel{?}{=}+f(+g)\;\}.
\]

The printed algorithm's rule scheme yields:

\[
\begin{aligned}
 \{-f(+g)\stackrel{?}{=}+f(+g)\}
 &\xrightarrow{\mathrm{Open},\,-f\sim +f}
 \{+g\stackrel{?}{=}+g\}\\
 &\xrightarrow{\mathrm{Clear}}\varnothing.
\end{aligned}
\]

However the two ground terms are **not recursively pointwise-compatible** in the strict sense \(\mathcal C\) of §2: they contain corresponding **same-signed** inner \(+g\) constructors. There is no substitution to remedy ground incompatibility.

Contrast

\[
 \{-f(+g)\stackrel{?}{=}+f(-g)\}
 \xrightarrow{\mathrm{Open}}\{+g\stackrel{?}{=}-g\}
 \xrightarrow{\mathrm{Open}}\varnothing,
\]

which *is* pointwise-compatible at both constructor levels.

**Conclusion (our derivation):** a naive extension of the **whole** B.2.1 rewrite system, with its syntactic `Clear` rule, to a nonreflexive compatibility relation accepts at least one ground equation that the strict *all-depth opposite-or-neutral* relation rejects. So **rewrite success**, **strict recursive compatibility after substitution**, and **literal equality** are three distinct mathematical judgments. This example uses **no variables**, and no diagram contraction, quotient or source-template issue.

This does **not** contradict the cited Appendix B.2.3 theorem *in its expressly stated ordinary-equality context* (§B.1.3). It instead proves that **one cannot transfer its correctness theorem to nonreflexive polarised symbols without first specifying a different solution relation and proving a new correctness theorem**.

The source does not tell us whether `Clear` on already-identical internally coloured subterms is intentionally admitted as a match or whether §49.7 intended strict compatible constructors at every depth. The discrepancy must be treated as a **source interpretation gate**, not an assumed error in the author's desired semantics. In particular, any claim that the internal `+g` and `+g` should necessarily be rejected by stellar resolution needs an independent source-based reading of its operational `solution`, not just the English word "compatible".

**Testable next obligation:** write down an explicit inductive relation \(\mathsf{Solves}_{\sim}(\theta,P)\) and verify `Open`, `Clear`, `Orient`, `Replace` separately against it. The example above tests whether that relation admits equal internally coloured subterms as an *equality case* in addition to opposite-colour matching. Until this is settled, "pointwise" should describe the **proposed strict semantic relation**, not a theorem that it is implemented by the thesis's generalized unification rules.


## 8. Positive corollary: exact algebraic reason the objective fragment avoids the orientation anomaly

The twist identity in §1 also supplies a **small theorem**, not merely a heuristic:

> **Neutral-substitution commutation.** If every substitution image \(\theta(x)\) is entirely uncoloured, then \(\theta^{\mathrm{op}}=\theta\) and therefore
> \[
> \mathrm{op}(\theta(t))=\theta(\mathrm{op}(t))
> \]
> for every ray \(t\).

**Proof.** \(\mathrm{op}\) fixes each uncoloured \(\theta(x)\), so \(\theta^{\mathrm{op}}(x)=\theta(x)\) for every variable. Substitute \(\theta^{\mathrm{op}}=\theta\) in the structural identity of §1. \(\square\)

For **objective** selected rays \(+f(a_1,\ldots,a_n)\) and \(-f(b_1,\ldots,b_n)\) whose arguments \(a_i,b_i\) are entirely uncoloured, each of the following reduces to **the same neutral first-order argument problem**:
- the original 2022 oriented equation \(r=\mathrm{op}(s)\);
- its reverse orientation \(s=\mathrm{op}(r)\);
- the source's underlying colour-erased equation \(E(r)=E(s)\).

Every principal unifier computed entirely within that neutral-language problem is common to these equations (up to standard first-order unifier identity/renaming conventions). Thus **the selected-variable-image orientation anomaly disappears in this fragment**, which is precisely the working scope Eng–Seiller 2022 explicitly selects after Definition 2.2.

This is still **only the one-edge algebraic coincidence**. It does not imply arbitrary graph contraction preserves local port identities, star-template indexing, multiplicity, or theorem-level actualisation. Nor does it prove the thesis intended to restrict all of §§49–51 to objective rays; §49.50 explicitly treats subjective rays.

The productive question is now: **which minimal invariant or restricted class makes the neutral-substitution commutation theorem available while retaining enough internal-colour dynamics for Girard's intended constructions?** The source does not give that general extension, and this document does not invent one.


## 9. New decisive comparison: the *single-edge* thesis §49.37 preservation claim

This is a **more direct** source-fidelity test than the previous multi-edge path; no residual dependency edge, MGU-order schedule, repeated template, graph loop, or connection choice is required.

**Input (from thesis §49.50, PDF p. 246):** independently rename the two stars to

\[
\varphi_L=[-f(+g(X_L))],\qquad
\varphi_R=[Y_R,+f(Y_R)].
\]

Select all occurring signed colours. Form a two-vertex, **one-edge** connected diagram, pairing the only ray of \(\varphi_L\) with the second ray of \(\varphi_R\). The remaining ray \(Y_R\) is **neutral**. It is unconnected and is also a degree-zero ray of the selected-colour dependency graph under the thesis's printed global-degree wording in §49.21. The only diagram equation is

\[
\operatorname{Prob}(\delta)=
  \{f(g(X_L))\stackrel?=f(Y_R)\}.
\]

There is an ordinary principal solution \(\mu(Y_R)=g(X_L)\). Thus the diagram is **correct** under §49.34's definition; its **literal actualisation** on that free ray is

\[
\boxed{\Downarrow\delta=[g(X_L)]}.
\]

The source's **§49.50 stated interaction** on these same stars instead gives

\[
\boxed{\varphi_L\mathbin{\nabla}\varphi_R=[+g(X_L)]}.
\]

The latter is also exactly the result obtained by extending Appendix B.2.1's compatible-head *Open* rule to the source §48.2 relation, then solving the argument equality \(+g(X_L)=Y_R\). The two output rays are **not α-equivalent**: bijective variable renaming cannot change a neutral `g` constructor into a positive `+g` constructor.

**Therefore:** if §49.50's description instantiates **the same fusion operation** used for the one-edge instance of §49.33, and §49.34's actualisation uses the **literal erased** principal solution of §49.27, then the equality of actualisations claimed in **§49.37**, and hence the one-edge base of §49.38's reduction-to-actualisation correspondence, **fails on this concrete correct one-edge diagram**.

This is a clean, **conditional clash of two source-stated prescriptions**. It requires **no hypothesis that a surviving coloured edge is retained**. The alternative source-consistency possibilities include:

1. the `solution` of coloured equations in §§49.30/49.50 is *not* the same operation that §49.33 uses for diagram contraction;
2. §49.34's `solution(Prob(δ))` implicitly returns a *colour-retaining decoration*, not the ordinary principal unifier of the **explicitly colour-erased** problem as written;
3. the diagram eligibility or evaluation has additional constraints not visible in the printed §§49.16–49.34 (these must be identified, not invented); or
4. one of the source examples/claims is incorrect in this general subjective fragment.

We **do not adjudicate** these explanations by preference. In particular, the thesis has further structural issues in §49.33's fresh index update and §49.21's use of globally degree-zero rays. Those must still be fixed for a completely faithful, well-typed theorem statement. This example *isolates the term-level discrepancy even before those issues*; it is **not** represented as a Lean refutation of the full published thesis.

### Lean evidence corresponding exactly to the one-edge calculation

The existing source-syntax module

- [`TranscendentalSyntax/RayDuality.lean`](../TranscendentalSyntax/RayDuality.lean) proves the polarity-twisted substitution law, `SourceDualDescent.opposite_subst`: reversing the polarity of `t` under `ν` is reversing `t` under the reversed images `fun x => Term.opposite (ν x)`. It replaces `Term.opposite_subst` of the former `PolaritySubstitution.lean`, removed in #258; and
- [`Experiments/PolarityOrientationExample.lean`](../Experiments/PolarityOrientationExample.lean) supplies oriented equation witnesses, an erased equation witness, and proof that the two one-edge residual rays cannot be made equal by variable renaming.

These are **compiler-checked term-algebra calculations when the commit's CI succeeds**. They do **not** yet encode source §49.33's entire typed contraction diagram, nor an execution/orthogonality theorem. The discussion above is a **mathematical source analysis** using the original definitions and an explicit example, not a replacement source calculus.

**Research priority:** ask whether this single-edge discrepancy can be reconciled by an exact sourced definition of coloured `solution` and the intended equivalence of operational fusion to erased actualisation. Further three-vertex variants are not the next bottleneck.


## 10. Stronger one-edge result: **no ordinary erased-equation solution** exposes the positive head

The previous §9 used the **principal** underlying unifier \(\mu(Y)=g(X)\). The same contradiction is not an artefact of its being principal or any selection among MGUs.

**Proposition (ordinary-erased solution-image rigidity).** Let \(X_L\) and \(Y_R\) have independently scoped variables, and let \(f,g,+g\) be *distinct constructors* with unary \(f,g\) and \(+g\) the positive variant of \(g\). For **every** substitution \(\eta\) on those scoped variables:

\[
\eta\bigl(f(g(X_L))\bigr)=\eta\bigl(f(Y_R)\bigr)
\quad\Longrightarrow\quad
\boxed{\eta(Y_R)=g(\eta(X_L)).}
\]

**Proof.** Substitution acts on variables, leaving function-symbol constructors unchanged (thesis §B.1.7). The equation becomes \(f(g(\eta X_L))=f(\eta Y_R)\). Injectivity of the freely generated \(f\)-constructor gives \(g(\eta X_L)=\eta Y_R\). \(\square\)

**Corollary.** No solution of the **literal syntactic** underlying equation can assign \(Y_R\) any term with the **positive head** \(+g\) (or negative head \(-g\)). That holds even when \(\eta X_L\) itself is a subjective or coloured term: the surrounding **plain** constructor \(g\) cannot be replaced by ordinary substitution. Bijective α-renamings cannot change this outer symbol either.

The thesis's **§49.50** interaction instead explicitly exposes \(+g(X_L)\). Consequently the hypothesis *"§49.34 uses a different principal unifier of the same erased equation"* **cannot** reconcile that example with ordinary §B.1.9 equation satisfaction. A genuine reconciliation must instead change at least one of:

1. the equality/solution notion on the erased equation;
2. the operation which transports an underlying solution back to the **coloured** free-ray output; or
3. the identification of §49.50's described interaction with the §49.33/§49.37 reduction operation.

No one of these alternatives is automatically licensed by the text.

### Exact eligibility of this small input under the printed structural conditions

Take two distinct constellation stars, \(L=[-f(+g(X))]\) indexed \(\{0\}\) and \(R=[Y,+f(Y)]\) indexed \(\{0,1\}\). The link uses the pair of ray positions **\(0\) and \(1\)**. The graph is the nonempty connected **two-vertex one-edge graph**. Its link is admitted by the §49.7 α-unifiability condition under the documented source-normalised existential duality reading; **both signed colours are selected**, so §49.10's colour-inclusion premise holds. The §49.16 incident-edge-to-port assignment is injective, its two endpoint positions are *literally unequal*, and no loop or repeated source template is present.

The neutral ray \(Y\) has zero degree in the source dependency graph (§49.15), so it is counted free even by **the thesis's anomalous globally degree-zero §49.21 definition**. Thus this particular example does *not* exploit the difference between global free rays and unmatched diagram ports. The underlying equation is explicitly solvable; hence this diagram is **correct** per §49.34 (and has a free ray as required by the earlier 2020 variant). **Saturation is not a premise of the thesis §49.37 one-step preservation claim.**

The only remaining source-fidelity qualifications are genuinely upstream: precisely what §49.7 means by generalized compatible-symbol α-unification, what §49.30's coloured `solution` means, and the independently identified type/index ambiguity in §49.33. The previous multi-edge counterexamples are no longer necessary to isolate the **term-level one-edge disagreement**.

A new [source-native Lean diagram fixture](../Calibration/OneEdgeSubjectiveDiagram.lean) models the actual linked graph, local injectivity, free port, solvable underlying problem, and (once compiled) its **principal** solution and witnessed actualisation. This note does **not** pre-empt the final CI check; a failed build is an unfinished proof, not a theorem. The algebraic statement above does not depend on the project's Lean encoding for its validity.
